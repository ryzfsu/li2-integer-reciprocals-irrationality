/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G034.Coordinates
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
def q11EdgeS003G034082P08U : Rat := ((1364663032631190394079 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082P08LogArgument : Rat := ((2240748576234976778405272288633603318258241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082P08AtanArgument : Rat := ((1364663032631190394079 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082P08U_exact : q11EdgeS003G034082X - pinnedEdge 8 = q11EdgeS003G034082P08U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 32 - (40 : Int) * 1307732443485794605000) * (1307732443485794605000 : Int) = (1364663032631190394079 : Int) * 1307732443485794605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G034082X - pinnedEdge 8) = N3.frac (1364663032631190394079) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082P08U = N3.frac (1364663032631190394079) (1307732443485794605000) := rfl
  have hInt9 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1364663032631190394079 : Int) * 1307732443485794605000 = (1364663032631190394079 : Int) * 1307732443485794605000 := rfl
  have hBridge12 : (q11EdgeS003G034082X - pinnedEdge 8) = q11EdgeS003G034082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082P08LogArgument_exact : q11EdgeS003G034082P08U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082P08LogArgument := by
  have hBridge1 : q11EdgeS003G034082P08U = N3.frac (1364663032631190394079) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1364663032631190394079 : Int) * (1364663032631190394079 : Int) * (1710164143745326980421736428247106025000000 : Int) = (1862305192630157418304647288633603318258241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082P08U * q11EdgeS003G034082P08U) = N3.frac (1862305192630157418304647288633603318258241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08U ^ 2) = (q11EdgeS003G034082P08U * q11EdgeS003G034082P08U) := pow_two q11EdgeS003G034082P08U
  have hBridge8 : (q11EdgeS003G034082P08U ^ 2) = N3.frac (1862305192630157418304647288633603318258241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt10 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123035504405000000 : Int) * (123035504405000000 : Int) * (68406565749813079216869457129884241 : Int) = (15137735344192774404025000000000000 : Int) * 261546488697158921 * 261546488697158921 := rfl
  have hBridge14 : (q11EdgeS003G034082Y * q11EdgeS003G034082Y) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G034082Y ^ 2) = (q11EdgeS003G034082Y * q11EdgeS003G034082Y) := pow_two q11EdgeS003G034082Y
  have hBridge16 : (q11EdgeS003G034082Y ^ 2) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := hBridge15.trans hBridge14
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1862305192630157418304647288633603318258241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (2240748576234976778405272288633603318258241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082P08U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (2240748576234976778405272288633603318258241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082P08LogArgument = N3.frac (2240748576234976778405272288633603318258241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2240748576234976778405272288633603318258241 : Int) * 1710164143745326980421736428247106025000000 = (2240748576234976778405272288633603318258241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082P08U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082P08AtanArgument_exact : q11EdgeS003G034082P08U / q11EdgeS003G034082Y = q11EdgeS003G034082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G034082P08U = N3.frac (1364663032631190394079) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1364663032631190394079 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (1364663032631190394079 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082P08U / q11EdgeS003G034082Y) = N3.frac (1364663032631190394079) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082P08AtanArgument = N3.frac (1364663032631190394079) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1364663032631190394079 : Int) * 615177522025000000000 = (1364663032631190394079 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082P08U / q11EdgeS003G034082Y) = q11EdgeS003G034082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082P08LogK : Int := 0
def q11EdgeS003G034082P08LogDown : Rat := ((720319486145 : Rat) / 549755813888)
def q11EdgeS003G034082P08LogUp : Rat := ((1440638972291 : Rat) / 1099511627776)
def q11EdgeS003G034082P08LogY : Rat := ((170563672257 : Rat) / 1270075300033)
theorem q11EdgeS003G034082P08LogK_exact : logRed q11EdgeS003G034082P08LogArgument = q11EdgeS003G034082P08LogK := by
  have hBridge1 : q11EdgeS003G034082P08LogArgument = N3.frac (2240748576234976778405272288633603318258241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-383127547505157214578026269823602057224639 : Int) * 2240748576234976778405272288633603318258241 + (501994214840949115675809448772174371498558 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082P08LogArgument.num = (2240748576234976778405272288633603318258241 : Int) ∧ q11EdgeS003G034082P08LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (-383127547505157214578026269823602057224639) (501994214840949115675809448772174371498558) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2240748576234976778405272288633603318258241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2240748576234976778405272288633603318258241 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2240748576234976778405272288633603318258241 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1710164143745326980421736428247106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1710164143745326980421736428247106025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1710164143745326980421736428247106025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2240748576234976778405272288633603318258241 : Int) * 1 * (1710164143745326980421736428247106025000000 : Int) = (2240748576234976778405272288633603318258241 : Int) * 1710164143745326980421736428247106025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082P08LogArgument / pow2z (0 : Int)) = N3.frac (2240748576234976778405272288633603318258241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2240748576234976778405272288633603318258241 : Int) * 3 ≤ (4 : Int) * 1710164143745326980421736428247106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118410846276377586471128847087614145225277 rfl
  have hBridge42 : (q11EdgeS003G034082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt45 : (2 : Int) * 1710164143745326980421736428247106025000000 ≤ (2240748576234976778405272288633603318258241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3301917441214276374372344009406597904774723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G034082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G034082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2240748576234976778405272288633603318258241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G034082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G034082P08LogDown_exact : rdn (q11EdgeS003G034082P08LogArgument / pow2z q11EdgeS003G034082P08LogK) = q11EdgeS003G034082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P08LogArgument = N3.frac (2240748576234976778405272288633603318258241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2240748576234976778405272288633603318258241 : Int) * 1 * (1710164143745326980421736428247106025000000 : Int) = (2240748576234976778405272288633603318258241 : Int) * 1710164143745326980421736428247106025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P08LogArgument / pow2z q11EdgeS003G034082P08LogK) = N3.frac (2240748576234976778405272288633603318258241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1710164143745326980421736428247106025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1440638972290 : Int) * 1710164143745326980421736428247106025000000 ≤ (2240748576234976778405272288633603318258241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398054525162060728871937287726495786502016 rfl
  have hInt18 : (2240748576234976778405272288633603318258241 : Int) * 1099511627776 < ((1440638972290 : Int)+1) * 1710164143745326980421736428247106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1312109618583266251549799140520610238497983 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082P08LogArgument / pow2z q11EdgeS003G034082P08LogK)) = N3.frac (1440638972290) 1099511627776 := root129_rdn_cert (1440638972290 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P08LogDown = N3.frac (720319486145) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1440638972290 : Int) * 549755813888 = (720319486145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082P08LogArgument / pow2z q11EdgeS003G034082P08LogK)) = q11EdgeS003G034082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P08LogUp_exact : rup (q11EdgeS003G034082P08LogArgument / pow2z q11EdgeS003G034082P08LogK) = q11EdgeS003G034082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P08LogArgument = N3.frac (2240748576234976778405272288633603318258241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2240748576234976778405272288633603318258241 : Int) * 1 * (1710164143745326980421736428247106025000000 : Int) = (2240748576234976778405272288633603318258241 : Int) * 1710164143745326980421736428247106025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P08LogArgument / pow2z q11EdgeS003G034082P08LogK) = N3.frac (2240748576234976778405272288633603318258241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1710164143745326980421736428247106025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1440638972291 : Int)-1) * 1710164143745326980421736428247106025000000 < (2240748576234976778405272288633603318258241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398054525162060728871937287726495786502015 rfl
  have hInt18 : (2240748576234976778405272288633603318258241 : Int) * 1099511627776 ≤ (1440638972291 : Int) * 1710164143745326980421736428247106025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1312109618583266251549799140520610238497984 rfl
  have hBridge19 : (rup (q11EdgeS003G034082P08LogArgument / pow2z q11EdgeS003G034082P08LogK)) = N3.frac (1440638972291) 1099511627776 := root129_rup_cert (1440638972291 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P08LogUp = N3.frac (1440638972291) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1440638972291 : Int) * 1099511627776 = (1440638972291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082P08LogArgument / pow2z q11EdgeS003G034082P08LogK)) = q11EdgeS003G034082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P08LogY_exact : logCoordinate q11EdgeS003G034082P08LogDown = q11EdgeS003G034082P08LogY := by
  have hBridge1 : q11EdgeS003G034082P08LogDown = N3.frac (720319486145) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((720319486145 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (170563672257 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082P08LogDown - (1 : Rat)) = N3.frac (170563672257) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((720319486145 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1270075300033 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082P08LogDown + (1 : Rat)) = N3.frac (1270075300033) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170563672257 : Int) * 549755813888 * (1270075300033 : Int) = (170563672257 : Int) * 549755813888 * (1270075300033 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082P08LogDown - (1 : Rat)) / (q11EdgeS003G034082P08LogDown + (1 : Rat))) = N3.frac (170563672257) (1270075300033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082P08LogDown = ((q11EdgeS003G034082P08LogDown - (1 : Rat)) / (q11EdgeS003G034082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082P08LogDown = N3.frac (170563672257) (1270075300033) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt23 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170563672257 : Int) * 1270075300033 = (170563672257 : Int) * 1270075300033 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082P08LogDown = q11EdgeS003G034082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082P08LogH0 : Rat := ((384586645284365550645511654216912599190489101309843964651831885067882359114748843013968843203711109856034297860958752451748 : Rat) / 382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715)
def q11EdgeS003G034082P08LogH1 : Rat := ((239573500632661003043308237574343642542637643222497718712241764066293192197015236909140288187608451 : Rat) / 710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305)
def q11EdgeS003G034082P08LogH2 : Rat := ((29765443941032823054369696369229038441283452411385565461749161534429501728 : Rat) / 146907803355151415127539783992087308724973128426336089827249678364710378915)
def q11EdgeS003G034082P08LogH3 : Rat := ((2639101572755777845885598964876892819281721721861 : Rat) / 18214444066727528180832589973687920571909579101447)
def q11EdgeS003G034082P08LogH4 : Rat := ((1636893785630654951916220 : Rat) / 14517821409785234728209801)
def q11EdgeS003G034082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P08LogP1 : Rat := ((29091966293793311474049 : Rat) / 1613091267753914969801089)
def q11EdgeS003G034082P08LogP2 : Rat := ((846342502839206143175396647555571797200454401 : Rat) / 2602063438103932597261798567669702938844225585921)
def q11EdgeS003G034082P08LogP3 : Rat := ((24621767565602855134614861850663345624519614793255650065389919339649 : Rat) / 4197365810147183289358279542631065963570660812181031137921419381848867969)
def q11EdgeS003G034082P08LogP4 : Rat := ((716295632112131658521937797812513974977785902708579145523278085468129726600439160880268801 : Rat) / 6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241)
def q11EdgeS003G034082P08LogP5 : Rat := ((20838448385797508149864136000281903280631727294596601539994022932917855749436542146946533923840195391920655845249 : Rat) / 10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449)
def q11EdgeS003G034082P08LogP6 : Rat := ((606231438054572747225071262876568777267487773971869617525851423426433821360006712270660270637319663451802693689518084945802312223443201 : Rat) / 17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961)
theorem q11EdgeS003G034082P08LogH6_exact : hsum (q11EdgeS003G034082P08LogY ^ 2) 6 0 = q11EdgeS003G034082P08LogH6 := by
  have hBridge1 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt2 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge6 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge8 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082P08LogH5_exact : hsum (q11EdgeS003G034082P08LogY ^ 2) 5 1 = q11EdgeS003G034082P08LogH5 := by
  have hBridge1 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt2 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge6 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge8 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29091966293793311474049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1613091267753914969801089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH6)) = q11EdgeS003G034082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 5 0 q11EdgeS003G034082P08LogH6 q11EdgeS003G034082P08LogH5 q11EdgeS003G034082P08LogH6_exact hBridge32
theorem q11EdgeS003G034082P08LogH4_exact : hsum (q11EdgeS003G034082P08LogY ^ 2) 4 2 = q11EdgeS003G034082P08LogH4 := by
  have hBridge1 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt2 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge6 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge8 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P08LogH4 = N3.frac (1636893785630654951916220) (14517821409785234728209801) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29091966293793311474049 : Int) * (1 : Int) * (1613091267753914969801089 : Int) = (2644724208526664679459 : Int) * 1613091267753914969801089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH5) = N3.frac (2644724208526664679459) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14517821409785234728209801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1613091267753914969801089 + (2644724208526664679459 : Int) * 9) * (14517821409785234728209801 : Int) = (1636893785630654951916220 : Int) * 9 * 1613091267753914969801089 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH5)) = N3.frac (1636893785630654951916220) (14517821409785234728209801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14517821409785234728209801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14517821409785234728209801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1636893785630654951916220 : Int) * 14517821409785234728209801 = (1636893785630654951916220 : Int) * 14517821409785234728209801 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH5)) = q11EdgeS003G034082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 4 1 q11EdgeS003G034082P08LogH5 q11EdgeS003G034082P08LogH4 q11EdgeS003G034082P08LogH5_exact hBridge32
theorem q11EdgeS003G034082P08LogH3_exact : hsum (q11EdgeS003G034082P08LogY ^ 2) 3 3 = q11EdgeS003G034082P08LogH3 := by
  have hBridge1 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt2 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge6 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge8 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P08LogH3 = N3.frac (2639101572755777845885598964876892819281721721861) (18214444066727528180832589973687920571909579101447) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P08LogH4 = N3.frac (1636893785630654951916220) (14517821409785234728209801) := rfl
  have hInt19 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14517821409785234728209801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2602063438103932597261798567669702938844225585921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29091966293793311474049 : Int) * (1636893785630654951916220 : Int) * (2602063438103932597261798567669702938844225585921 : Int) = (5291162093120749803400056743884268633928019420 : Int) * 1613091267753914969801089 * 14517821409785234728209801 := rfl
  have hBridge23 : ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH4) = N3.frac (5291162093120749803400056743884268633928019420) (2602063438103932597261798567669702938844225585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2602063438103932597261798567669702938844225585921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18214444066727528180832589973687920571909579101447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2602063438103932597261798567669702938844225585921 + (5291162093120749803400056743884268633928019420 : Int) * 7) * (18214444066727528180832589973687920571909579101447 : Int) = (2639101572755777845885598964876892819281721721861 : Int) * 7 * 2602063438103932597261798567669702938844225585921 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH4)) = N3.frac (2639101572755777845885598964876892819281721721861) (18214444066727528180832589973687920571909579101447) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18214444066727528180832589973687920571909579101447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18214444066727528180832589973687920571909579101447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2639101572755777845885598964876892819281721721861 : Int) * 18214444066727528180832589973687920571909579101447 = (2639101572755777845885598964876892819281721721861 : Int) * 18214444066727528180832589973687920571909579101447 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH4)) = q11EdgeS003G034082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 3 2 q11EdgeS003G034082P08LogH4 q11EdgeS003G034082P08LogH3 q11EdgeS003G034082P08LogH4_exact hBridge32
theorem q11EdgeS003G034082P08LogH2_exact : hsum (q11EdgeS003G034082P08LogY ^ 2) 2 4 = q11EdgeS003G034082P08LogH2 := by
  have hBridge1 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt2 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge6 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge8 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P08LogH2 = N3.frac (29765443941032823054369696369229038441283452411385565461749161534429501728) (146907803355151415127539783992087308724973128426336089827249678364710378915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P08LogH3 = N3.frac (2639101572755777845885598964876892819281721721861) (18214444066727528180832589973687920571909579101447) := rfl
  have hInt19 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18214444066727528180832589973687920571909579101447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29381560671030283025507956798417461744994625685267217965449935672942075783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29091966293793311474049 : Int) * (2639101572755777845885598964876892819281721721861 : Int) * (29381560671030283025507956798417461744994625685267217965449935672942075783 : Int) = (76776654000508005772347914162315339257765345223669499259845172297485189 : Int) * 1613091267753914969801089 * 18214444066727528180832589973687920571909579101447 := rfl
  have hBridge23 : ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH3) = N3.frac (76776654000508005772347914162315339257765345223669499259845172297485189) (29381560671030283025507956798417461744994625685267217965449935672942075783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29381560671030283025507956798417461744994625685267217965449935672942075783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (146907803355151415127539783992087308724973128426336089827249678364710378915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29381560671030283025507956798417461744994625685267217965449935672942075783 + (76776654000508005772347914162315339257765345223669499259845172297485189 : Int) * 5) * (146907803355151415127539783992087308724973128426336089827249678364710378915 : Int) = (29765443941032823054369696369229038441283452411385565461749161534429501728 : Int) * 5 * 29381560671030283025507956798417461744994625685267217965449935672942075783 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH3)) = N3.frac (29765443941032823054369696369229038441283452411385565461749161534429501728) (146907803355151415127539783992087308724973128426336089827249678364710378915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (146907803355151415127539783992087308724973128426336089827249678364710378915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (146907803355151415127539783992087308724973128426336089827249678364710378915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29765443941032823054369696369229038441283452411385565461749161534429501728 : Int) * 146907803355151415127539783992087308724973128426336089827249678364710378915 = (29765443941032823054369696369229038441283452411385565461749161534429501728 : Int) * 146907803355151415127539783992087308724973128426336089827249678364710378915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH3)) = q11EdgeS003G034082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 2 3 q11EdgeS003G034082P08LogH3 q11EdgeS003G034082P08LogH2 q11EdgeS003G034082P08LogH3_exact hBridge32
theorem q11EdgeS003G034082P08LogH1_exact : hsum (q11EdgeS003G034082P08LogY ^ 2) 1 5 = q11EdgeS003G034082P08LogH1 := by
  have hBridge1 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt2 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge6 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge8 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P08LogH1 = N3.frac (239573500632661003043308237574343642542637643222497718712241764066293192197015236909140288187608451) (710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P08LogH2 = N3.frac (29765443941032823054369696369229038441283452411385565461749161534429501728) (146907803355151415127539783992087308724973128426336089827249678364710378915) := rfl
  have hInt19 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (146907803355151415127539783992087308724973128426336089827249678364710378915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (236975694757104039334969417160862614093553975895310975009818185222290461695259648910187951369638435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29091966293793311474049 : Int) * (29765443941032823054369696369229038441283452411385565461749161534429501728 : Int) * (236975694757104039334969417160862614093553975895310975009818185222290461695259648910187951369638435 : Int) = (865935291852321236112940137827009483027889109062247900807859614667576833918529332984112272656672 : Int) * 1613091267753914969801089 * 146907803355151415127539783992087308724973128426336089827249678364710378915 := rfl
  have hBridge23 : ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH2) = N3.frac (865935291852321236112940137827009483027889109062247900807859614667576833918529332984112272656672) (236975694757104039334969417160862614093553975895310975009818185222290461695259648910187951369638435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (236975694757104039334969417160862614093553975895310975009818185222290461695259648910187951369638435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 236975694757104039334969417160862614093553975895310975009818185222290461695259648910187951369638435 + (865935291852321236112940137827009483027889109062247900807859614667576833918529332984112272656672 : Int) * 3) * (710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305 : Int) = (239573500632661003043308237574343642542637643222497718712241764066293192197015236909140288187608451 : Int) * 3 * 236975694757104039334969417160862614093553975895310975009818185222290461695259648910187951369638435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH2)) = N3.frac (239573500632661003043308237574343642542637643222497718712241764066293192197015236909140288187608451) (710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239573500632661003043308237574343642542637643222497718712241764066293192197015236909140288187608451 : Int) * 710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305 = (239573500632661003043308237574343642542637643222497718712241764066293192197015236909140288187608451 : Int) * 710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH2)) = q11EdgeS003G034082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 1 4 q11EdgeS003G034082P08LogH2 q11EdgeS003G034082P08LogH1 q11EdgeS003G034082P08LogH2_exact hBridge32
theorem q11EdgeS003G034082P08LogH0_exact : hsum (q11EdgeS003G034082P08LogY ^ 2) 0 6 = q11EdgeS003G034082P08LogH0 := by
  have hBridge1 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt2 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge6 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge8 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P08LogH0 = N3.frac (384586645284365550645511654216912599190489101309843964651831885067882359114748843013968843203711109856034297860958752451748) (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P08LogH1 = N3.frac (239573500632661003043308237574343642542637643222497718712241764066293192197015236909140288187608451) (710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305) := rfl
  have hInt19 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29091966293793311474049 : Int) * (239573500632661003043308237574343642542637643222497718712241764066293192197015236909140288187608451 : Int) * (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 : Int) = (2323221401763814827453823000373215687794940658410345115707749262131536149587876339941782196657571383159128821972953196033 : Int) * 1613091267753914969801089 * 710927084271312118004908251482587842280661927685932925029454555666871385085778946730563854108915305 := rfl
  have hBridge23 : ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH1) = N3.frac (2323221401763814827453823000373215687794940658410345115707749262131536149587876339941782196657571383159128821972953196033) (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 + (2323221401763814827453823000373215687794940658410345115707749262131536149587876339941782196657571383159128821972953196033 : Int) * 1) * (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 : Int) = (384586645284365550645511654216912599190489101309843964651831885067882359114748843013968843203711109856034297860958752451748 : Int) * 1 * 382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH1)) = N3.frac (384586645284365550645511654216912599190489101309843964651831885067882359114748843013968843203711109856034297860958752451748) (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (384586645284365550645511654216912599190489101309843964651831885067882359114748843013968843203711109856034297860958752451748 : Int) * 382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 = (384586645284365550645511654216912599190489101309843964651831885067882359114748843013968843203711109856034297860958752451748 : Int) * 382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P08LogY ^ 2) * q11EdgeS003G034082P08LogH1)) = q11EdgeS003G034082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 0 5 q11EdgeS003G034082P08LogH1 q11EdgeS003G034082P08LogH0 q11EdgeS003G034082P08LogH1_exact hBridge32
theorem q11EdgeS003G034082P08LogP0_exact : (q11EdgeS003G034082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P08LogP0 := by
  have hBridge1 : q11EdgeS003G034082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082P08LogP1_exact : (q11EdgeS003G034082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P08LogP1 := by
  have hBridge1 : q11EdgeS003G034082P08LogP1 = N3.frac (29091966293793311474049) (1613091267753914969801089) := rfl
  have hBridge2 : q11EdgeS003G034082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt4 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge8 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge10 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29091966293793311474049 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1 * 1613091267753914969801089 := rfl
  have hBridge15 : (q11EdgeS003G034082P08LogP0 * (q11EdgeS003G034082P08LogY ^ 2)) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29091966293793311474049 : Int) * 1613091267753914969801089 = (29091966293793311474049 : Int) * 1613091267753914969801089 := rfl
  have hBridge19 : (q11EdgeS003G034082P08LogP0 * (q11EdgeS003G034082P08LogY ^ 2)) = q11EdgeS003G034082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 0 q11EdgeS003G034082P08LogP0 q11EdgeS003G034082P08LogP1 q11EdgeS003G034082P08LogP0_exact hBridge19
theorem q11EdgeS003G034082P08LogP2_exact : (q11EdgeS003G034082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P08LogP2 := by
  have hBridge1 : q11EdgeS003G034082P08LogP2 = N3.frac (846342502839206143175396647555571797200454401) (2602063438103932597261798567669702938844225585921) := rfl
  have hBridge2 : q11EdgeS003G034082P08LogP1 = N3.frac (29091966293793311474049) (1613091267753914969801089) := rfl
  have hBridge3 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt4 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge8 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge10 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge9.trans hBridge8
  have hInt11 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2602063438103932597261798567669702938844225585921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29091966293793311474049 : Int) * (29091966293793311474049 : Int) * (2602063438103932597261798567669702938844225585921 : Int) = (846342502839206143175396647555571797200454401 : Int) * 1613091267753914969801089 * 1613091267753914969801089 := rfl
  have hBridge15 : (q11EdgeS003G034082P08LogP1 * (q11EdgeS003G034082P08LogY ^ 2)) = N3.frac (846342502839206143175396647555571797200454401) (2602063438103932597261798567669702938844225585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2602063438103932597261798567669702938844225585921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2602063438103932597261798567669702938844225585921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (846342502839206143175396647555571797200454401 : Int) * 2602063438103932597261798567669702938844225585921 = (846342502839206143175396647555571797200454401 : Int) * 2602063438103932597261798567669702938844225585921 := rfl
  have hBridge19 : (q11EdgeS003G034082P08LogP1 * (q11EdgeS003G034082P08LogY ^ 2)) = q11EdgeS003G034082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 1 q11EdgeS003G034082P08LogP1 q11EdgeS003G034082P08LogP2 q11EdgeS003G034082P08LogP1_exact hBridge19
theorem q11EdgeS003G034082P08LogP3_exact : (q11EdgeS003G034082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P08LogP3 := by
  have hBridge1 : q11EdgeS003G034082P08LogP3 = N3.frac (24621767565602855134614861850663345624519614793255650065389919339649) (4197365810147183289358279542631065963570660812181031137921419381848867969) := rfl
  have hBridge2 : q11EdgeS003G034082P08LogP2 = N3.frac (846342502839206143175396647555571797200454401) (2602063438103932597261798567669702938844225585921) := rfl
  have hBridge3 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt4 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge8 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge10 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge9.trans hBridge8
  have hInt11 : (2602063438103932597261798567669702938844225585921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4197365810147183289358279542631065963570660812181031137921419381848867969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (846342502839206143175396647555571797200454401 : Int) * (29091966293793311474049 : Int) * (4197365810147183289358279542631065963570660812181031137921419381848867969 : Int) = (24621767565602855134614861850663345624519614793255650065389919339649 : Int) * 2602063438103932597261798567669702938844225585921 * 1613091267753914969801089 := rfl
  have hBridge15 : (q11EdgeS003G034082P08LogP2 * (q11EdgeS003G034082P08LogY ^ 2)) = N3.frac (24621767565602855134614861850663345624519614793255650065389919339649) (4197365810147183289358279542631065963570660812181031137921419381848867969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4197365810147183289358279542631065963570660812181031137921419381848867969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4197365810147183289358279542631065963570660812181031137921419381848867969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24621767565602855134614861850663345624519614793255650065389919339649 : Int) * 4197365810147183289358279542631065963570660812181031137921419381848867969 = (24621767565602855134614861850663345624519614793255650065389919339649 : Int) * 4197365810147183289358279542631065963570660812181031137921419381848867969 := rfl
  have hBridge19 : (q11EdgeS003G034082P08LogP2 * (q11EdgeS003G034082P08LogY ^ 2)) = q11EdgeS003G034082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 2 q11EdgeS003G034082P08LogP2 q11EdgeS003G034082P08LogP3 q11EdgeS003G034082P08LogP2_exact hBridge19
theorem q11EdgeS003G034082P08LogP4_exact : (q11EdgeS003G034082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P08LogP4 := by
  have hBridge1 : q11EdgeS003G034082P08LogP4 = N3.frac (716295632112131658521937797812513974977785902708579145523278085468129726600439160880268801) (6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241) := rfl
  have hBridge2 : q11EdgeS003G034082P08LogP3 = N3.frac (24621767565602855134614861850663345624519614793255650065389919339649) (4197365810147183289358279542631065963570660812181031137921419381848867969) := rfl
  have hBridge3 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt4 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge8 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge10 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge9.trans hBridge8
  have hInt11 : (4197365810147183289358279542631065963570660812181031137921419381848867969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24621767565602855134614861850663345624519614793255650065389919339649 : Int) * (29091966293793311474049 : Int) * (6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241 : Int) = (716295632112131658521937797812513974977785902708579145523278085468129726600439160880268801 : Int) * 4197365810147183289358279542631065963570660812181031137921419381848867969 * 1613091267753914969801089 := rfl
  have hBridge15 : (q11EdgeS003G034082P08LogP3 * (q11EdgeS003G034082P08LogY ^ 2)) = N3.frac (716295632112131658521937797812513974977785902708579145523278085468129726600439160880268801) (6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (716295632112131658521937797812513974977785902708579145523278085468129726600439160880268801 : Int) * 6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241 = (716295632112131658521937797812513974977785902708579145523278085468129726600439160880268801 : Int) * 6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241 := rfl
  have hBridge19 : (q11EdgeS003G034082P08LogP3 * (q11EdgeS003G034082P08LogY ^ 2)) = q11EdgeS003G034082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 3 q11EdgeS003G034082P08LogP3 q11EdgeS003G034082P08LogP4 q11EdgeS003G034082P08LogP3_exact hBridge19
theorem q11EdgeS003G034082P08LogP5_exact : (q11EdgeS003G034082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P08LogP5 := by
  have hBridge1 : q11EdgeS003G034082P08LogP5 = N3.frac (20838448385797508149864136000281903280631727294596601539994022932917855749436542146946533923840195391920655845249) (10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449) := rfl
  have hBridge2 : q11EdgeS003G034082P08LogP4 = N3.frac (716295632112131658521937797812513974977785902708579145523278085468129726600439160880268801) (6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241) := rfl
  have hBridge3 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt4 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge8 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge10 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge9.trans hBridge8
  have hInt11 : (6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (716295632112131658521937797812513974977785902708579145523278085468129726600439160880268801 : Int) * (29091966293793311474049 : Int) * (10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449 : Int) = (20838448385797508149864136000281903280631727294596601539994022932917855749436542146946533923840195391920655845249 : Int) * 6770734135917258266713411918881788974101542168437456428851948149208298905578847111719655753418241 * 1613091267753914969801089 := rfl
  have hBridge15 : (q11EdgeS003G034082P08LogP4 * (q11EdgeS003G034082P08LogY ^ 2)) = N3.frac (20838448385797508149864136000281903280631727294596601539994022932917855749436542146946533923840195391920655845249) (10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20838448385797508149864136000281903280631727294596601539994022932917855749436542146946533923840195391920655845249 : Int) * 10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449 = (20838448385797508149864136000281903280631727294596601539994022932917855749436542146946533923840195391920655845249 : Int) * 10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449 := rfl
  have hBridge19 : (q11EdgeS003G034082P08LogP4 * (q11EdgeS003G034082P08LogY ^ 2)) = q11EdgeS003G034082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 4 q11EdgeS003G034082P08LogP4 q11EdgeS003G034082P08LogP5 q11EdgeS003G034082P08LogP4_exact hBridge19
theorem q11EdgeS003G034082P08LogP6_exact : (q11EdgeS003G034082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P08LogP6 := by
  have hBridge1 : q11EdgeS003G034082P08LogP6 = N3.frac (606231438054572747225071262876568777267487773971869617525851423426433821360006712270660270637319663451802693689518084945802312223443201) (17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961) := rfl
  have hBridge2 : q11EdgeS003G034082P08LogP5 = N3.frac (20838448385797508149864136000281903280631727294596601539994022932917855749436542146946533923840195391920655845249) (10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449) := rfl
  have hBridge3 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hInt4 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge8 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge10 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge9.trans hBridge8
  have hInt11 : (10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20838448385797508149864136000281903280631727294596601539994022932917855749436542146946533923840195391920655845249 : Int) * (29091966293793311474049 : Int) * (17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961 : Int) = (606231438054572747225071262876568777267487773971869617525851423426433821360006712270660270637319663451802693689518084945802312223443201 : Int) * 10921812110931478166230223749043982385791261732898103415317832451592880656147456190686487457344386813510719115399594264449 * 1613091267753914969801089 := rfl
  have hBridge15 : (q11EdgeS003G034082P08LogP5 * (q11EdgeS003G034082P08LogY ^ 2)) = N3.frac (606231438054572747225071262876568777267487773971869617525851423426433821360006712270660270637319663451802693689518084945802312223443201) (17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (606231438054572747225071262876568777267487773971869617525851423426433821360006712270660270637319663451802693689518084945802312223443201 : Int) * 17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961 = (606231438054572747225071262876568777267487773971869617525851423426433821360006712270660270637319663451802693689518084945802312223443201 : Int) * 17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961 := rfl
  have hBridge19 : (q11EdgeS003G034082P08LogP5 * (q11EdgeS003G034082P08LogY ^ 2)) = q11EdgeS003G034082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08LogY ^ 2) 5 q11EdgeS003G034082P08LogP5 q11EdgeS003G034082P08LogP6 q11EdgeS003G034082P08LogP5_exact hBridge19
def q11EdgeS003G034082P08LogPositive : QI := ⟨((9284710473 : Rat) / 34359738368), ((148555367579 : Rat) / 549755813888)⟩
theorem q11EdgeS003G034082P08LogPositive_exact : logPos q11EdgeS003G034082P08LogArgument q11EdgeS003G034082P08LogK = q11EdgeS003G034082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082P08LogArgument q11EdgeS003G034082P08LogK q11EdgeS003G034082P08LogDown q11EdgeS003G034082P08LogUp q11EdgeS003G034082P08LogY q11EdgeS003G034082P08LogH0 q11EdgeS003G034082P08LogP6 q11EdgeS003G034082P08LogPositive
    q11EdgeS003G034082P08LogDown_exact q11EdgeS003G034082P08LogUp_exact q11EdgeS003G034082P08LogY_exact q11EdgeS003G034082P08LogH0_exact q11EdgeS003G034082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P08LogDown = N3.frac (720319486145) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G034082P08LogUp = N3.frac (1440638972291) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P08LogY = N3.frac (170563672257) (1270075300033) := rfl
  have hBridge7 : q11EdgeS003G034082P08LogH0 = N3.frac (384586645284365550645511654216912599190489101309843964651831885067882359114748843013968843203711109856034297860958752451748) (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715) := rfl
  have hBridge8 : q11EdgeS003G034082P08LogP6 = N3.frac (606231438054572747225071262876568777267487773971869617525851423426433821360006712270660270637319663451802693689518084945802312223443201) (17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (720319486145 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 720319486144 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1270075300033 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270075300032 rfl
  have hInt15 : (0 : Int) * 1270075300033 ≤ (170563672257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170563672257 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G034082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170563672257 : Int) * (384586645284365550645511654216912599190489101309843964651831885067882359114748843013968843203711109856034297860958752451748 : Int) * (485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595 : Int) = (65596510520701640346482384577927392554740586587342695394684546759380778897079998314704525845007203627594356434107684808975541078755236 : Int) * 1270075300033 * 382263423882601735818057831216539383502694160651433619536124135805750822965160966674027061007053538472875169038985799255715 := rfl
  have hBridge21 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogH0) = N3.frac (65596510520701640346482384577927392554740586587342695394684546759380778897079998314704525845007203627594356434107684808975541078755236) (485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (65596510520701640346482384577927392554740586587342695394684546759380778897079998314704525845007203627594356434107684808975541078755236 : Int) * (485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595 : Int) = (131193021041403280692964769155854785109481173174685390789369093518761557794159996629409051690014407255188712868215369617951082157510472 : Int) * 1 * 485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogH0)) = N3.frac (131193021041403280692964769155854785109481173174685390789369093518761557794159996629409051690014407255188712868215369617951082157510472) (485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22376033902050628526017123668535754911820674524114162830130124001883117003489639237593584374401947747876097643110905008424363013985214824505348212421771403713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170563672257 : Int) * (606231438054572747225071262876568777267487773971869617525851423426433821360006712270660270637319663451802693689518084945802312223443201 : Int) * (22376033902050628526017123668535754911820674524114162830130124001883117003489639237593584374401947747876097643110905008424363013985214824505348212421771403713 : Int) = (103401060312229943737861161094748167970571016701492464581215265410183190256748270879052998677974711589934815962288724756970111189992151087418974657 : Int) * 1270075300033 * 17617879744192520313133221705990470482752470659167477155391965543897422570568079146775657917730036192807628373489550794428651464813991206794184961 := rfl
  have hBridge31 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) = N3.frac (103401060312229943737861161094748167970571016701492464581215265410183190256748270879052998677974711589934815962288724756970111189992151087418974657) (22376033902050628526017123668535754911820674524114162830130124001883117003489639237593584374401947747876097643110905008424363013985214824505348212421771403713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1270075300033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (170563672257 : Int) * (170563672257 : Int) * (1613091267753914969801089 : Int) = (29091966293793311474049 : Int) * 1270075300033 * 1270075300033 := rfl
  have hBridge36 : (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) = N3.frac (29091966293793311474049) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G034082P08LogY ^ 2) = (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogY) := pow_two q11EdgeS003G034082P08LogY
  have hBridge38 : (q11EdgeS003G034082P08LogY ^ 2) = N3.frac (29091966293793311474049) (1613091267753914969801089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1613091267753914969801089 - (29091966293793311474049 : Int) * 1) * (1613091267753914969801089 : Int) = (1583999301460121658327040 : Int) * 1 * 1613091267753914969801089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2)) = N3.frac (1583999301460121658327040) (1613091267753914969801089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (22376033902050628526017123668535754911820674524114162830130124001883117003489639237593584374401947747876097643110905008424363013985214824505348212421771403713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1613091267753914969801089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21972483999400891472777499564619148377389613687583473573854989280873814391988385990218313405662258114171193682891597589841498401430977900160094152766972231680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1583999301460121658327040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (103401060312229943737861161094748167970571016701492464581215265410183190256748270879052998677974711589934815962288724756970111189992151087418974657 : Int) * 1613091267753914969801089 * (21972483999400891472777499564619148377389613687583473573854989280873814391988385990218313405662258114171193682891597589841498401430977900160094152766972231680 : Int) = (103401060312229943737861161094748167970571016701492464581215265410183190256748270879052998677974711589934815962288724756970111189992151087418974657 : Int) * 22376033902050628526017123668535754911820674524114162830130124001883117003489639237593584374401947747876097643110905008424363013985214824505348212421771403713 * (1583999301460121658327040 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) / ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2))) = N3.frac (103401060312229943737861161094748167970571016701492464581215265410183190256748270879052998677974711589934815962288724756970111189992151087418974657) (21972483999400891472777499564619148377389613687583473573854989280873814391988385990218313405662258114171193682891597589841498401430977900160094152766972231680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21972483999400891472777499564619148377389613687583473573854989280873814391988385990218313405662258114171193682891597589841498401430977900160094152766972231680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (103401060312229943737861161094748167970571016701492464581215265410183190256748270879052998677974711589934815962288724756970111189992151087418974657 : Int) * (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) = (103401060312229943737861161094748167970571016701492464581215265410183190256748270879052998677974711589934815962288724756970111189992151087418974657 : Int) * 1 * 21972483999400891472777499564619148377389613687583473573854989280873814391988385990218313405662258114171193682891597589841498401430977900160094152766972231680 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) / ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2)))) = N3.frac (103401060312229943737861161094748167970571016701492464581215265410183190256748270879052998677974711589934815962288724756970111189992151087418974657) (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G034082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G034082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G034082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G034082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1440638972291 : Int) * 549755813888 - (720319486145 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G034082P08LogUp - q11EdgeS003G034082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1440638972290 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (720319486145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1440638972290 : Int) = (1 : Int) * 1099511627776 * (720319486145 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G034082P08LogUp - q11EdgeS003G034082P08LogDown) / q11EdgeS003G034082P08LogDown) = N3.frac (1) (1440638972290) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((131193021041403280692964769155854785109481173174685390789369093518761557794159996629409051690014407255188712868215369617951082157510472 : Int) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 - (103401060312229943737861161094748167970571016701492464581215265410183190256748270879052998677974711589934815962288724756970111189992151087418974657 : Int) * 485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595) * (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) = (2968709338268396640820166052275956083309962532285151093989915690820977366292465766406591645513173851231272676712776927021100692611684067570618269452506750527 : Int) * 485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595 * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) / ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2))))) = N3.frac (2968709338268396640820166052275956083309962532285151093989915690820977366292465766406591645513173851231272676712776927021100692611684067570618269452506750527) (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G034082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2968709338268396640820166052275956083309962532285151093989915690820977366292465766406591645513173851231272676712776927021100692611684067570618269452506750527 : Int) * 1 + (0 : Int) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840) * (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) = (2968709338268396640820166052275956083309962532285151093989915690820977366292465766406591645513173851231272676712776927021100692611684067570618269452506750527 : Int) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) / ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2))))) + ((q11EdgeS003G034082P08LogK : Rat) * L2.lo)) = N3.frac (2968709338268396640820166052275956083309962532285151093989915690820977366292465766406591645513173851231272676712776927021100692611684067570618269452506750527) (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((131193021041403280692964769155854785109481173174685390789369093518761557794159996629409051690014407255188712868215369617951082157510472 : Int) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 + (103401060312229943737861161094748167970571016701492464581215265410183190256748270879052998677974711589934815962288724756970111189992151087418974657 : Int) * 485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595) * (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) = (2968709338475198761444625939751678405499458868226293127392900619983407897112832146920088187271279848587222099892646558945678142125624289950602571627344699841 : Int) * 485503332779337257387766402681691530894145136553206657063926032065421814684313481454655233616894718005231238949345481263728536714938595 * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) / ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2))))) = N3.frac (2968709338475198761444625939751678405499458868226293127392900619983407897112832146920088187271279848587222099892646558945678142125624289950602571627344699841) (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1440638972290 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2968709338475198761444625939751678405499458868226293127392900619983407897112832146920088187271279848587222099892646558945678142125624289950602571627344699841 : Int) * 1440638972290 + (1 : Int) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840) * (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) = (2968709338482824712297695684410091355771478733179529340419180763548277564547196614217054034922240842362179092283622963163113571584396750992751496117120934337 : Int) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 * 1440638972290 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) / ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2))))) + ((q11EdgeS003G034082P08LogUp - q11EdgeS003G034082P08LogDown) / q11EdgeS003G034082P08LogDown)) = N3.frac (2968709338482824712297695684410091355771478733179529340419180763548277564547196614217054034922240842362179092283622963163113571584396750992751496117120934337) (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G034082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2968709338482824712297695684410091355771478733179529340419180763548277564547196614217054034922240842362179092283622963163113571584396750992751496117120934337 : Int) * 1 + (0 : Int) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840) * (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Int) = (2968709338482824712297695684410091355771478733179529340419180763548277564547196614217054034922240842362179092283622963163113571584396750992751496117120934337 : Int) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) / ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2))))) + ((q11EdgeS003G034082P08LogUp - q11EdgeS003G034082P08LogDown) / q11EdgeS003G034082P08LogDown)) + ((q11EdgeS003G034082P08LogK : Rat) * L2.hi)) = N3.frac (2968709338482824712297695684410091355771478733179529340419180763548277564547196614217054034922240842362179092283622963163113571584396750992751496117120934337) (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (297110735136 : Int) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 ≤ (2968709338268396640820166052275956083309962532285151093989915690820977366292465766406591645513173851231272676712776927021100692611684067570618269452506750527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298475200452870122594827572581528125930597900716844392666876591439313742523757871133501403783295369297054788498883348210426671247674366664769467898461683712 rfl
  have hInt114 : (2968709338268396640820166052275956083309962532285151093989915690820977366292465766406591645513173851231272676712776927021100692611684067570618269452506750527 : Int) * 1099511627776 < ((297110735136 : Int)+1) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10687766799247575613793922209728046062764208943074892394260618048997593453470435123975655299047833687788542052946915446710322529467814583415277608485024432127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) / ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2))))) + ((q11EdgeS003G034082P08LogK : Rat) * L2.lo))) = N3.frac (297110735136) 1099511627776 := root129_rdn_cert (297110735136 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((297110735158 : Int)-1) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 < (2968709338482824712297695684410091355771478733179529340419180763548277564547196614217054034922240842362179092283622963163113571584396750992751496117120934337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5353551117870592893508632342419414525712906959976071624966353879130891395487732276230840796103053257121958566119016315318098692053080611328889323796018757631 rfl
  have hInt118 : (2968709338482824712297695684410091355771478733179529340419180763548277564547196614217054034922240842362179092283622963163113571584396750992751496117120934337 : Int) * 1099511627776 ≤ (297110735158 : Int) * 10986241999700445736388749782309574188694806843791736786927494640436907195994192995109156702831129057085596841445798794920749200715488950080047076383486115840 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5632690881829852842880117439890159662981899883815665161961140761306015800506460718878315906728075799963638275326782479602650508662408338751157752587467358208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) / ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2))))) + ((q11EdgeS003G034082P08LogUp - q11EdgeS003G034082P08LogDown) / q11EdgeS003G034082P08LogDown)) + ((q11EdgeS003G034082P08LogK : Rat) * L2.hi))) = N3.frac (297110735158) 1099511627776 := root129_rup_cert (297110735158 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G034082P08LogPositive.lo = N3.frac (9284710473) (34359738368) := rfl
  have hBridge121 : q11EdgeS003G034082P08LogPositive.hi = N3.frac (148555367579) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (297110735136 : Int) * 34359738368 = (9284710473 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) / ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2))))) + ((q11EdgeS003G034082P08LogK : Rat) * L2.lo))) = q11EdgeS003G034082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (297110735158 : Int) * 549755813888 = (148555367579 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P08LogY * q11EdgeS003G034082P08LogP6) / ((1 : Rat) - (q11EdgeS003G034082P08LogY ^ 2))))) + ((q11EdgeS003G034082P08LogUp - q11EdgeS003G034082P08LogDown) / q11EdgeS003G034082P08LogDown)) + ((q11EdgeS003G034082P08LogK : Rat) * L2.hi))) = q11EdgeS003G034082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G034082P08LogValue : QI := ⟨((9284710473 : Rat) / 34359738368), ((148555367579 : Rat) / 549755813888)⟩
theorem q11EdgeS003G034082P08LogValue_exact : logI q11EdgeS003G034082P08LogArgument = q11EdgeS003G034082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082P08LogArgument q11EdgeS003G034082P08LogK q11EdgeS003G034082P08LogPositive q11EdgeS003G034082P08LogValue q11EdgeS003G034082P08LogK_exact q11EdgeS003G034082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P08LogArgument = N3.frac (2240748576234976778405272288633603318258241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (2240748576234976778405272288633603318258241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2240748576234976778405272288633603318258240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P08LogPositive.lo = N3.frac (9284710473) (34359738368) := rfl
  have hBridge10 : q11EdgeS003G034082P08LogPositive.hi = N3.frac (148555367579) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G034082P08LogValue.lo = N3.frac (9284710473) (34359738368) := rfl
  have hBridge12 : q11EdgeS003G034082P08LogValue.hi = N3.frac (148555367579) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9284710473 : Int) * 34359738368 = (9284710473 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS003G034082P08LogPositive.lo = q11EdgeS003G034082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (148555367579 : Int) * 549755813888 = (148555367579 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G034082P08LogPositive.hi = q11EdgeS003G034082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082P08AtanMagnitude : Rat := ((1364663032631190394079 : Rat) / 615177522025000000000)
def q11EdgeS003G034082P08AtanReduced : Rat := ((615177522025000000000 : Rat) / 1364663032631190394079)
def q11EdgeS003G034082P08AtanRatio : Rat := ((-134307988581190394079 : Rat) / 3344503587287380788158)
def q11EdgeS003G034082P08AtanDown : Rat := ((-44153995143 : Rat) / 1099511627776)
def q11EdgeS003G034082P08AtanUp : Rat := ((-22076997571 : Rat) / 549755813888)
def q11EdgeS003G034082P08AtanIndex : Nat := 2
theorem q11EdgeS003G034082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082P08AtanArgument = q11EdgeS003G034082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082P08AtanArgument = N3.frac (1364663032631190394079) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (1364663032631190394079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1364663032631190394079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082P08AtanMagnitude = N3.frac (1364663032631190394079) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1364663032631190394079 : Int) * 615177522025000000000 = (1364663032631190394079 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082P08AtanArgument = q11EdgeS003G034082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082P08AtanMagnitude = q11EdgeS003G034082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G034082P08AtanMagnitude = N3.frac (1364663032631190394079) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (1 : Int) * 615177522025000000000 < (1364663032631190394079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749485510606190394078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1364663032631190394079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1364663032631190394079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 615177522025000000000 * (1364663032631190394079 : Int) = (615177522025000000000 : Int) * 1 * (1364663032631190394079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082P08AtanMagnitude) = N3.frac (615177522025000000000) (1364663032631190394079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082P08AtanReduced = N3.frac (615177522025000000000) (1364663032631190394079) := rfl
  have hInt14 : (1364663032631190394079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1364663032631190394079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615177522025000000000 : Int) * 1364663032631190394079 = (615177522025000000000 : Int) * 1364663032631190394079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082P08AtanMagnitude) = q11EdgeS003G034082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082P08AtanIndex_exact : atIdx q11EdgeS003G034082P08AtanReduced = q11EdgeS003G034082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G034082P08AtanReduced = N3.frac (615177522025000000000) (1364663032631190394079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1364663032631190394079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364663032631190394078 rfl
  have hInt12 : (1 : Int) * 1364663032631190394079 ≤ (615177522025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3556757143568809605921 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1364663032631190394079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364663032631190394078 rfl
  have hInt24 : (3 : Int) * 1364663032631190394079 ≤ (615177522025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 827431078306428817763 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1364663032631190394079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364663032631190394078 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (615177522025000000000 : Int) * 8 < (5 : Int) * 1364663032631190394079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1901894986955951970394 rfl
  have hBridge37 : q11EdgeS003G034082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G034082P08AtanIndex]
theorem q11EdgeS003G034082P08AtanRatio_exact : (q11EdgeS003G034082P08AtanReduced - (q11EdgeS003G034082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082P08AtanReduced * ((q11EdgeS003G034082P08AtanIndex : Rat) / 4)) = q11EdgeS003G034082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G034082P08AtanReduced = N3.frac (615177522025000000000) (1364663032631190394079) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G034082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G034082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G034082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1364663032631190394079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2729326065262380788158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((615177522025000000000 : Int) * 2 - (1 : Int) * 1364663032631190394079) * (2729326065262380788158 : Int) = (-134307988581190394079 : Int) * 1364663032631190394079 * 2 := rfl
  have hBridge16 : (q11EdgeS003G034082P08AtanReduced - ((q11EdgeS003G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-134307988581190394079) (2729326065262380788158) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1364663032631190394079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1364663032631190394079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615177522025000000000 : Int) * (1 : Int) * (1364663032631190394079 : Int) = (307588761012500000000 : Int) * 1364663032631190394079 * 2 := rfl
  have hBridge22 : (q11EdgeS003G034082P08AtanReduced * ((q11EdgeS003G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (307588761012500000000) (1364663032631190394079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1364663032631190394079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1364663032631190394079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1364663032631190394079 + (307588761012500000000 : Int) * 1) * (1364663032631190394079 : Int) = (1672251793643690394079 : Int) * 1 * 1364663032631190394079 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082P08AtanReduced * ((q11EdgeS003G034082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1672251793643690394079) (1364663032631190394079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2729326065262380788158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1364663032631190394079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3344503587287380788158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1672251793643690394079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-134307988581190394079 : Int) * 1364663032631190394079 * (3344503587287380788158 : Int) = (-134307988581190394079 : Int) * 2729326065262380788158 * (1672251793643690394079 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P08AtanReduced - ((q11EdgeS003G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P08AtanReduced * ((q11EdgeS003G034082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-134307988581190394079) (3344503587287380788158) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082P08AtanRatio = N3.frac (-134307988581190394079) (3344503587287380788158) := rfl
  have hInt35 : (3344503587287380788158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3344503587287380788158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-134307988581190394079 : Int) * 3344503587287380788158 = (-134307988581190394079 : Int) * 3344503587287380788158 := rfl
  have hBridge38 : ((q11EdgeS003G034082P08AtanReduced - ((q11EdgeS003G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P08AtanReduced * ((q11EdgeS003G034082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082P08AtanDown_exact : rdn q11EdgeS003G034082P08AtanRatio = q11EdgeS003G034082P08AtanDown := by
  have hBridge1 : q11EdgeS003G034082P08AtanRatio = N3.frac (-134307988581190394079) (3344503587287380788158) := rfl
  have hInt2 : 0 < (3344503587287380788158 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-44153995143 : Int) * 3344503587287380788158 ≤ (-134307988581190394079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608016935943641578290 rfl
  have hInt4 : (-134307988581190394079 : Int) * 1099511627776 < ((-44153995143 : Int)+1) * 3344503587287380788158 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2736486651343739209867 rfl
  have hBridge5 : (rdn q11EdgeS003G034082P08AtanRatio) = N3.frac (-44153995143) 1099511627776 := root129_rdn_cert (-44153995143 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44153995143 : Int) * 1099511627776 = (-44153995143 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082P08AtanRatio) = q11EdgeS003G034082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082P08AtanUp_exact : rup q11EdgeS003G034082P08AtanRatio = q11EdgeS003G034082P08AtanUp := by
  have hBridge1 : q11EdgeS003G034082P08AtanRatio = N3.frac (-134307988581190394079) (3344503587287380788158) := rfl
  have hInt2 : 0 < (3344503587287380788158 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-44153995142 : Int)-1) * 3344503587287380788158 < (-134307988581190394079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608016935943641578289 rfl
  have hInt4 : (-134307988581190394079 : Int) * 1099511627776 ≤ (-44153995142 : Int) * 3344503587287380788158 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2736486651343739209868 rfl
  have hBridge5 : (rup q11EdgeS003G034082P08AtanRatio) = N3.frac (-44153995142) 1099511627776 := root129_rup_cert (-44153995142 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P08AtanUp = N3.frac (-22076997571) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44153995142 : Int) * 549755813888 = (-22076997571 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082P08AtanRatio) = q11EdgeS003G034082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082P08AtanH0 : Rat := ((993632305228673835649034402848726038247672873418087665679289633557555375477497270512900307249977839536129051964059853044237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G034082P08AtanH1 : Rat := ((821560221329150073691013982465157150205657349499129383436906455800438977958182888145229089470019881 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G034082P08AtanH2 : Rat := ((135890708378750140451385678253982424200826153162839334751987270394453453357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G034082P08AtanH3 : Rat := ((16056380096941872344925199553695507959209643868071 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G034082P08AtanH4 : Rat := ((13280637838177128313453895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G034082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P08AtanP1 : Rat := ((1949575287088067590449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G034082P08AtanP2 : Rat := ((3800843800024521164857771168213492796021601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G034082P08AtanP3 : Rat := ((7410031142609707612156343925554172097653431398330329253425288849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G034082P08AtanP4 : Rat := ((14446413592184842234837476140572004331922974318594068605378776059953056931773258603201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G034082P08AtanP5 : Rat := ((28164370926376725592726395538154662418398680349165507096732904360210816822854021748293796567683871468427249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G034082P08AtanP6 : Rat := ((54908561534445728951557675894759280410303907085228990572005960978314031035057390196288987574403175683980270508779670199083744801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G034082P08AtanH6_exact : hsum (-q11EdgeS003G034082P08AtanDown ^ 2) 6 0 = q11EdgeS003G034082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge8 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (-1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082P08AtanH5_exact : hsum (-q11EdgeS003G034082P08AtanDown ^ 2) 5 1 = q11EdgeS003G034082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge8 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (-1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1949575287088067590449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH6)) = q11EdgeS003G034082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P08AtanDown ^ 2) 5 0 q11EdgeS003G034082P08AtanH6 q11EdgeS003G034082P08AtanH5 q11EdgeS003G034082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1ad750c7b19526a2 : q11EdgeS003G034082P08AtanH4 = N3.frac (13280637838177128313453895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanH4_exact : hsum (-q11EdgeS003G034082P08AtanDown ^ 2) 4 2 = q11EdgeS003G034082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge8 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (-1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P08AtanH4 = N3.frac (13280637838177128313453895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ad750c7b19526a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1949575287088067590449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1949575287088067590449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH5) = N3.frac (-1949575287088067590449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1949575287088067590449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280637838177128313453895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH5)) = N3.frac (13280637838177128313453895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280637838177128313453895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280637838177128313453895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH5)) = q11EdgeS003G034082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P08AtanDown ^ 2) 4 1 q11EdgeS003G034082P08AtanH5 q11EdgeS003G034082P08AtanH4 q11EdgeS003G034082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e98e6ccde27db784 : q11EdgeS003G034082P08AtanH3 = N3.frac (16056380096941872344925199553695507959209643868071) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanH3_exact : hsum (-q11EdgeS003G034082P08AtanDown ^ 2) 3 3 = q11EdgeS003G034082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge8 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (-1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P08AtanH3 = N3.frac (16056380096941872344925199553695507959209643868071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e98e6ccde27db784
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P08AtanH4 = N3.frac (13280637838177128313453895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ad750c7b19526a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1949575287088067590449 : Int) * (13280637838177128313453895 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2876844814008536473619086597657893857944872095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH4) = N3.frac (-2876844814008536473619086597657893857944872095) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2876844814008536473619086597657893857944872095 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16056380096941872344925199553695507959209643868071 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH4)) = N3.frac (16056380096941872344925199553695507959209643868071) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16056380096941872344925199553695507959209643868071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16056380096941872344925199553695507959209643868071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH4)) = q11EdgeS003G034082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P08AtanDown ^ 2) 3 2 q11EdgeS003G034082P08AtanH4 q11EdgeS003G034082P08AtanH3 q11EdgeS003G034082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9d3a138c774afea7 : q11EdgeS003G034082P08AtanH2 = N3.frac (135890708378750140451385678253982424200826153162839334751987270394453453357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanH2_exact : hsum (-q11EdgeS003G034082P08AtanDown ^ 2) 2 4 = q11EdgeS003G034082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge8 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (-1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P08AtanH2 = N3.frac (135890708378750140451385678253982424200826153162839334751987270394453453357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d3a138c774afea7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P08AtanH3 = N3.frac (16056380096941872344925199553695507959209643868071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e98e6ccde27db784
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1949575287088067590449 : Int) * (16056380096941872344925199553695507959209643868071 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-31303121837090585305645860644460303578021379316665004675281421015653879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH3) = N3.frac (-31303121837090585305645860644460303578021379316665004675281421015653879) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-31303121837090585305645860644460303578021379316665004675281421015653879 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135890708378750140451385678253982424200826153162839334751987270394453453357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH3)) = N3.frac (135890708378750140451385678253982424200826153162839334751987270394453453357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135890708378750140451385678253982424200826153162839334751987270394453453357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135890708378750140451385678253982424200826153162839334751987270394453453357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH3)) = q11EdgeS003G034082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P08AtanDown ^ 2) 2 3 q11EdgeS003G034082P08AtanH3 q11EdgeS003G034082P08AtanH2 q11EdgeS003G034082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a4c181762d9b2ee9 : q11EdgeS003G034082P08AtanH1 = N3.frac (821560221329150073691013982465157150205657349499129383436906455800438977958182888145229089470019881) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanH1_exact : hsum (-q11EdgeS003G034082P08AtanDown ^ 2) 1 5 = q11EdgeS003G034082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge8 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (-1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P08AtanH1 = N3.frac (821560221329150073691013982465157150205657349499129383436906455800438977958182888145229089470019881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4c181762d9b2ee9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P08AtanH2 = N3.frac (135890708378750140451385678253982424200826153162839334751987270394453453357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d3a138c774afea7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1949575287088067590449 : Int) * (135890708378750140451385678253982424200826153162839334751987270394453453357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-264929166800102677023124803373471305461297202727310997568187737038538822454574537870438000187293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH2) = N3.frac (-264929166800102677023124803373471305461297202727310997568187737038538822454574537870438000187293) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-264929166800102677023124803373471305461297202727310997568187737038538822454574537870438000187293 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821560221329150073691013982465157150205657349499129383436906455800438977958182888145229089470019881 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH2)) = N3.frac (821560221329150073691013982465157150205657349499129383436906455800438977958182888145229089470019881) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821560221329150073691013982465157150205657349499129383436906455800438977958182888145229089470019881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821560221329150073691013982465157150205657349499129383436906455800438977958182888145229089470019881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH2)) = q11EdgeS003G034082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P08AtanDown ^ 2) 1 4 q11EdgeS003G034082P08AtanH2 q11EdgeS003G034082P08AtanH1 q11EdgeS003G034082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a174b8627310ea9a : q11EdgeS003G034082P08AtanH0 = N3.frac (993632305228673835649034402848726038247672873418087665679289633557555375477497270512900307249977839536129051964059853044237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanH0_exact : hsum (-q11EdgeS003G034082P08AtanDown ^ 2) 0 6 = q11EdgeS003G034082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge8 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (-1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P08AtanH0 = N3.frac (993632305228673835649034402848726038247672873418087665679289633557555375477497270512900307249977839536129051964059853044237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a174b8627310ea9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P08AtanH1 = N3.frac (821560221329150073691013982465157150205657349499129383436906455800438977958182888145229089470019881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4c181762d9b2ee9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1949575287088067590449 : Int) * (821560221329150073691013982465157150205657349499129383436906455800438977958182888145229089470019881 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-533897834785971368494478372433533369263856821163386760514218710593958998986589419513153762875225566693669245447931905523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH1) = N3.frac (-533897834785971368494478372433533369263856821163386760514218710593958998986589419513153762875225566693669245447931905523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-533897834785971368494478372433533369263856821163386760514218710593958998986589419513153762875225566693669245447931905523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993632305228673835649034402848726038247672873418087665679289633557555375477497270512900307249977839536129051964059853044237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH1)) = N3.frac (993632305228673835649034402848726038247672873418087665679289633557555375477497270512900307249977839536129051964059853044237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993632305228673835649034402848726038247672873418087665679289633557555375477497270512900307249977839536129051964059853044237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993632305228673835649034402848726038247672873418087665679289633557555375477497270512900307249977839536129051964059853044237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P08AtanDown ^ 2)) * q11EdgeS003G034082P08AtanH1)) = q11EdgeS003G034082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P08AtanDown ^ 2) 0 5 q11EdgeS003G034082P08AtanH1 q11EdgeS003G034082P08AtanH0 q11EdgeS003G034082P08AtanH1_exact hBridge33
theorem q11EdgeS003G034082P08AtanP0_exact : (q11EdgeS003G034082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G034082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_438477535042d4d4 : q11EdgeS003G034082P08AtanP1 = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanP1_exact : (q11EdgeS003G034082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G034082P08AtanP1 = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_438477535042d4d4
  have hBridge2 : q11EdgeS003G034082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge10 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1949575287088067590449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P08AtanP0 * (q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1949575287088067590449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1949575287088067590449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P08AtanP0 * (q11EdgeS003G034082P08AtanDown ^ 2)) = q11EdgeS003G034082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08AtanDown ^ 2) 0 q11EdgeS003G034082P08AtanP0 q11EdgeS003G034082P08AtanP1 q11EdgeS003G034082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_62889c87d1837651 : q11EdgeS003G034082P08AtanP2 = N3.frac (3800843800024521164857771168213492796021601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanP2_exact : (q11EdgeS003G034082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G034082P08AtanP2 = N3.frac (3800843800024521164857771168213492796021601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62889c87d1837651
  have hBridge2 : q11EdgeS003G034082P08AtanP1 = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_438477535042d4d4
  have hBridge3 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge10 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1949575287088067590449 : Int) * (1949575287088067590449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3800843800024521164857771168213492796021601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P08AtanP1 * (q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (3800843800024521164857771168213492796021601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3800843800024521164857771168213492796021601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3800843800024521164857771168213492796021601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P08AtanP1 * (q11EdgeS003G034082P08AtanDown ^ 2)) = q11EdgeS003G034082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08AtanDown ^ 2) 1 q11EdgeS003G034082P08AtanP1 q11EdgeS003G034082P08AtanP2 q11EdgeS003G034082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a21f81db27c8dc64 : q11EdgeS003G034082P08AtanP3 = N3.frac (7410031142609707612156343925554172097653431398330329253425288849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanP3_exact : (q11EdgeS003G034082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G034082P08AtanP3 = N3.frac (7410031142609707612156343925554172097653431398330329253425288849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a21f81db27c8dc64
  have hBridge2 : q11EdgeS003G034082P08AtanP2 = N3.frac (3800843800024521164857771168213492796021601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62889c87d1837651
  have hBridge3 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge10 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3800843800024521164857771168213492796021601 : Int) * (1949575287088067590449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7410031142609707612156343925554172097653431398330329253425288849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P08AtanP2 * (q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (7410031142609707612156343925554172097653431398330329253425288849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7410031142609707612156343925554172097653431398330329253425288849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7410031142609707612156343925554172097653431398330329253425288849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P08AtanP2 * (q11EdgeS003G034082P08AtanDown ^ 2)) = q11EdgeS003G034082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08AtanDown ^ 2) 2 q11EdgeS003G034082P08AtanP2 q11EdgeS003G034082P08AtanP3 q11EdgeS003G034082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_254a461684e52f75 : q11EdgeS003G034082P08AtanP4 = N3.frac (14446413592184842234837476140572004331922974318594068605378776059953056931773258603201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanP4_exact : (q11EdgeS003G034082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G034082P08AtanP4 = N3.frac (14446413592184842234837476140572004331922974318594068605378776059953056931773258603201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_254a461684e52f75
  have hBridge2 : q11EdgeS003G034082P08AtanP3 = N3.frac (7410031142609707612156343925554172097653431398330329253425288849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a21f81db27c8dc64
  have hBridge3 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge10 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7410031142609707612156343925554172097653431398330329253425288849 : Int) * (1949575287088067590449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14446413592184842234837476140572004331922974318594068605378776059953056931773258603201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P08AtanP3 * (q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (14446413592184842234837476140572004331922974318594068605378776059953056931773258603201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14446413592184842234837476140572004331922974318594068605378776059953056931773258603201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14446413592184842234837476140572004331922974318594068605378776059953056931773258603201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P08AtanP3 * (q11EdgeS003G034082P08AtanDown ^ 2)) = q11EdgeS003G034082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08AtanDown ^ 2) 3 q11EdgeS003G034082P08AtanP3 q11EdgeS003G034082P08AtanP4 q11EdgeS003G034082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d23f9ab21278a1b : q11EdgeS003G034082P08AtanP5 = N3.frac (28164370926376725592726395538154662418398680349165507096732904360210816822854021748293796567683871468427249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanP5_exact : (q11EdgeS003G034082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G034082P08AtanP5 = N3.frac (28164370926376725592726395538154662418398680349165507096732904360210816822854021748293796567683871468427249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d23f9ab21278a1b
  have hBridge2 : q11EdgeS003G034082P08AtanP4 = N3.frac (14446413592184842234837476140572004331922974318594068605378776059953056931773258603201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_254a461684e52f75
  have hBridge3 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge10 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14446413592184842234837476140572004331922974318594068605378776059953056931773258603201 : Int) * (1949575287088067590449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (28164370926376725592726395538154662418398680349165507096732904360210816822854021748293796567683871468427249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P08AtanP4 * (q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (28164370926376725592726395538154662418398680349165507096732904360210816822854021748293796567683871468427249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28164370926376725592726395538154662418398680349165507096732904360210816822854021748293796567683871468427249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (28164370926376725592726395538154662418398680349165507096732904360210816822854021748293796567683871468427249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P08AtanP4 * (q11EdgeS003G034082P08AtanDown ^ 2)) = q11EdgeS003G034082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08AtanDown ^ 2) 4 q11EdgeS003G034082P08AtanP4 q11EdgeS003G034082P08AtanP5 q11EdgeS003G034082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_212f947b44aa0245 : q11EdgeS003G034082P08AtanP6 = N3.frac (54908561534445728951557675894759280410303907085228990572005960978314031035057390196288987574403175683980270508779670199083744801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanP6_exact : (q11EdgeS003G034082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G034082P08AtanP6 = N3.frac (54908561534445728951557675894759280410303907085228990572005960978314031035057390196288987574403175683980270508779670199083744801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_212f947b44aa0245
  have hBridge2 : q11EdgeS003G034082P08AtanP5 = N3.frac (28164370926376725592726395538154662418398680349165507096732904360210816822854021748293796567683871468427249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d23f9ab21278a1b
  have hBridge3 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44153995143 : Int) * (-44153995143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1949575287088067590449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P08AtanDown ^ 2) = (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanDown) := pow_two q11EdgeS003G034082P08AtanDown
  have hBridge10 : (q11EdgeS003G034082P08AtanDown ^ 2) = N3.frac (1949575287088067590449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28164370926376725592726395538154662418398680349165507096732904360210816822854021748293796567683871468427249 : Int) * (1949575287088067590449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (54908561534445728951557675894759280410303907085228990572005960978314031035057390196288987574403175683980270508779670199083744801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P08AtanP5 * (q11EdgeS003G034082P08AtanDown ^ 2)) = N3.frac (54908561534445728951557675894759280410303907085228990572005960978314031035057390196288987574403175683980270508779670199083744801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54908561534445728951557675894759280410303907085228990572005960978314031035057390196288987574403175683980270508779670199083744801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (54908561534445728951557675894759280410303907085228990572005960978314031035057390196288987574403175683980270508779670199083744801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P08AtanP5 * (q11EdgeS003G034082P08AtanDown ^ 2)) = q11EdgeS003G034082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P08AtanDown ^ 2) 5 q11EdgeS003G034082P08AtanP5 q11EdgeS003G034082P08AtanP6 q11EdgeS003G034082P08AtanP5_exact hBridge19
def q11EdgeS003G034082P08AtanSeries : QI := ⟨((-689507054531417586179685079927280076761870304985966544153963860751168553184896044506468983033805691065317303768920731777098394776269338679228822691261436050663 : Rat) / (5005 * 2 ^ 520)), ((-689507054515793232818540622147419508267142987744686336729060684482872887297430184494961610024083601540520700485135216875670518075265175003790141358227217531673 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G034082P08AtanShifted : QI := ⟨((693852197313955425724525329584344956877767706234091425130371482371937957038917100973443060748762446570418757546297405710600000809817425019446653215293625188906768808326118857 : Rat) / (477313995361328125 * 2 ^ 520)), ((138770439463089096035452315022786682020894833132022245329402237188401726533410470686367216177046166144284582136406026646218101982342004911319532728706374982470741397960514059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G034082P08AtanPositive : QI := ⟨((375926737836033057963946987818666617021981451622020567068104036737656432448471788260490693771840219444308236219101819896231436138985374986616106648596179331828923484976063989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1879633689181655344280662844619181633366321724752433703735582033978575607506176130409507063821172179446140717637287402154917783723848693547932109855725224578707510246649184823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G034082P08AtanValue : QI := ⟨((315363292995 : Rat) / 274877906944), ((630726585991 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2f5dbfb5a32c3671 : q11EdgeS003G034082P08AtanSeries.lo = N3.frac (-689507054531417586179685079927280076761870304985966544153963860751168553184896044506468983033805691065317303768920731777098394776269338679228822691261436050663) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba6133d8477c298c : q11EdgeS003G034082P08AtanSeries.hi = N3.frac (-689507054515793232818540622147419508267142987744686336729060684482872887297430184494961610024083601540520700485135216875670518075265175003790141358227217531673) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanSeries_exact : atser q11EdgeS003G034082P08AtanRatio = q11EdgeS003G034082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082P08AtanRatio q11EdgeS003G034082P08AtanDown q11EdgeS003G034082P08AtanUp q11EdgeS003G034082P08AtanH0 q11EdgeS003G034082P08AtanP6 q11EdgeS003G034082P08AtanSeries
    q11EdgeS003G034082P08AtanDown_exact q11EdgeS003G034082P08AtanUp_exact q11EdgeS003G034082P08AtanH0_exact q11EdgeS003G034082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P08AtanDown = N3.frac (-44153995143) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082P08AtanUp = N3.frac (-22076997571) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G034082P08AtanH0 = N3.frac (993632305228673835649034402848726038247672873418087665679289633557555375477497270512900307249977839536129051964059853044237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a174b8627310ea9a
  have hBridge7 : q11EdgeS003G034082P08AtanP6 = N3.frac (54908561534445728951557675894759280410303907085228990572005960978314031035057390196288987574403175683980270508779670199083744801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_212f947b44aa0245
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-44153995143 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44153995142 rfl
  have hBridge11 : q11EdgeS003G034082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-44153995143 : Int) * (993632305228673835649034402848726038247672873418087665679289633557555375477497270512900307249977839536129051964059853044237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-43872835978994758043578645276022554856525380283955096598751562275790549859786955788022357285158729213735875533442293361876534262140891 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanH0) = N3.frac (-43872835978994758043578645276022554856525380283955096598751562275790549859786955788022357285158729213735875533442293361876534262140891) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G034082P08AtanDown) = N3.frac (44153995143) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-44153995143) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (44153995143 : Int) * (54908561534445728951557675894759280410303907085228990572005960978314031035057390196288987574403175683980270508779670199083744801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2424432359301033343324172103741569446390733760595124136759143992803525254650675269453199773984585170274240566952483696827485510993605501543 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G034082P08AtanDown) * q11EdgeS003G034082P08AtanP6) = N3.frac (2424432359301033343324172103741569446390733760595124136759143992803525254650675269453199773984585170274240566952483696827485510993605501543) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2424432359301033343324172103741569446390733760595124136759143992803525254650675269453199773984585170274240566952483696827485510993605501543 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2424432359301033343324172103741569446390733760595124136759143992803525254650675269453199773984585170274240566952483696827485510993605501543 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G034082P08AtanDown) * q11EdgeS003G034082P08AtanP6) / (13 : Rat)) = N3.frac (2424432359301033343324172103741569446390733760595124136759143992803525254650675269453199773984585170274240566952483696827485510993605501543) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-43872835978994758043578645276022554856525380283955096598751562275790549859786955788022357285158729213735875533442293361876534262140891 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2424432359301033343324172103741569446390733760595124136759143992803525254650675269453199773984585170274240566952483696827485510993605501543 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-689507054531417586179685079927280076761870304985966544153963860751168553184896044506468983033805691065317303768920731777098394776269338679228822691261436050663 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanH0) - (((-q11EdgeS003G034082P08AtanDown) * q11EdgeS003G034082P08AtanP6) / (13 : Rat))) = N3.frac (-689507054531417586179685079927280076761870304985966544153963860751168553184896044506468983033805691065317303768920731777098394776269338679228822691261436050663) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-43872835978994758043578645276022554856525380283955096598751562275790549859786955788022357285158729213735875533442293361876534262140891 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2424432359301033343324172103741569446390733760595124136759143992803525254650675269453199773984585170274240566952483696827485510993605501543 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-689507054531417584312872163265484402402257785104958070433098865092922967880355170047754536952785733586353477800790150665933158222856892122064979226185199862553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanH0) + (((-q11EdgeS003G034082P08AtanDown) * q11EdgeS003G034082P08AtanP6) / (13 : Rat))) = N3.frac (-689507054531417584312872163265484402402257785104958070433098865092922967880355170047754536952785733586353477800790150665933158222856892122064979226185199862553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-22076997571 : Int) * 1099511627776 - (-44153995143 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G034082P08AtanUp - q11EdgeS003G034082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-689507054531417584312872163265484402402257785104958070433098865092922967880355170047754536952785733586353477800790150665933158222856892122064979226185199862553 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-689507054515793232818540622147419508267142987744686336729060684482872887297430184494961610024083601540520700485135216875670518075265175003790141358227217531673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanH0) + (((-q11EdgeS003G034082P08AtanDown) * q11EdgeS003G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P08AtanUp - q11EdgeS003G034082P08AtanDown)) = N3.frac (-689507054515793232818540622147419508267142987744686336729060684482872887297430184494961610024083601540520700485135216875670518075265175003790141358227217531673) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G034082P08AtanSeries.lo = N3.frac (-689507054531417586179685079927280076761870304985966544153963860751168553184896044506468983033805691065317303768920731777098394776269338679228822691261436050663) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f5dbfb5a32c3671
  have hBridge53 : q11EdgeS003G034082P08AtanSeries.hi = N3.frac (-689507054515793232818540622147419508267142987744686336729060684482872887297430184494961610024083601540520700485135216875670518075265175003790141358227217531673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba6133d8477c298c
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-689507054531417586179685079927280076761870304985966544153963860751168553184896044506468983033805691065317303768920731777098394776269338679228822691261436050663 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-689507054531417586179685079927280076761870304985966544153963860751168553184896044506468983033805691065317303768920731777098394776269338679228822691261436050663 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanH0) - (((-q11EdgeS003G034082P08AtanDown) * q11EdgeS003G034082P08AtanP6) / (13 : Rat))) = q11EdgeS003G034082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-689507054515793232818540622147419508267142987744686336729060684482872887297430184494961610024083601540520700485135216875670518075265175003790141358227217531673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-689507054515793232818540622147419508267142987744686336729060684482872887297430184494961610024083601540520700485135216875670518075265175003790141358227217531673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G034082P08AtanDown * q11EdgeS003G034082P08AtanH0) + (((-q11EdgeS003G034082P08AtanDown) * q11EdgeS003G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P08AtanUp - q11EdgeS003G034082P08AtanDown)) = q11EdgeS003G034082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f009d6d0826bb215 : q11EdgeS003G034082P08AtanShifted.lo = N3.frac (693852197313955425724525329584344956877767706234091425130371482371937957038917100973443060748762446570418757546297405710600000809817425019446653215293625188906768808326118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13dbf01d4191845f : q11EdgeS003G034082P08AtanShifted.hi = N3.frac (138770439463089096035452315022786682020894833132022245329402237188401726533410470686367216177046166144284582136406026646218101982342004911319532728706374982470741397960514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanShifted_exact : atanS q11EdgeS003G034082P08AtanReduced = q11EdgeS003G034082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082P08AtanReduced q11EdgeS003G034082P08AtanRatio q11EdgeS003G034082P08AtanIndex q11EdgeS003G034082P08AtanSeries q11EdgeS003G034082P08AtanShifted
    q11EdgeS003G034082P08AtanIndex_exact q11EdgeS003G034082P08AtanRatio_exact q11EdgeS003G034082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082P08AtanSeries.lo = N3.frac (-689507054531417586179685079927280076761870304985966544153963860751168553184896044506468983033805691065317303768920731777098394776269338679228822691261436050663) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f5dbfb5a32c3671
  have hBridge9 : q11EdgeS003G034082P08AtanSeries.hi = N3.frac (-689507054515793232818540622147419508267142987744686336729060684482872887297430184494961610024083601540520700485135216875670518075265175003790141358227217531673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba6133d8477c298c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-689507054531417586179685079927280076761870304985966544153963860751168553184896044506468983033805691065317303768920731777098394776269338679228822691261436050663 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (693852197313955425724525329584344956877767706234091425130371482371937957038917100973443060748762446570418757546297405710600000809817425019446653215293625188906768808326118857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G034082P08AtanSeries.lo) = N3.frac (693852197313955425724525329584344956877767706234091425130371482371937957038917100973443060748762446570418757546297405710600000809817425019446653215293625188906768808326118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-689507054515793232818540622147419508267142987744686336729060684482872887297430184494961610024083601540520700485135216875670518075265175003790141358227217531673 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (138770439463089096035452315022786682020894833132022245329402237188401726533410470686367216177046166144284582136406026646218101982342004911319532728706374982470741397960514059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G034082P08AtanSeries.hi) = N3.frac (138770439463089096035452315022786682020894833132022245329402237188401726533410470686367216177046166144284582136406026646218101982342004911319532728706374982470741397960514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082P08AtanShifted.lo = N3.frac (693852197313955425724525329584344956877767706234091425130371482371937957038917100973443060748762446570418757546297405710600000809817425019446653215293625188906768808326118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f009d6d0826bb215
  have hBridge21 : q11EdgeS003G034082P08AtanShifted.hi = N3.frac (138770439463089096035452315022786682020894833132022245329402237188401726533410470686367216177046166144284582136406026646218101982342004911319532728706374982470741397960514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13dbf01d4191845f
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (693852197313955425724525329584344956877767706234091425130371482371937957038917100973443060748762446570418757546297405710600000809817425019446653215293625188906768808326118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (693852197313955425724525329584344956877767706234091425130371482371937957038917100973443060748762446570418757546297405710600000809817425019446653215293625188906768808326118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G034082P08AtanSeries.lo) = q11EdgeS003G034082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (138770439463089096035452315022786682020894833132022245329402237188401726533410470686367216177046166144284582136406026646218101982342004911319532728706374982470741397960514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (138770439463089096035452315022786682020894833132022245329402237188401726533410470686367216177046166144284582136406026646218101982342004911319532728706374982470741397960514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G034082P08AtanSeries.hi) = q11EdgeS003G034082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eb2014b079641049 : q11EdgeS003G034082P08AtanPositive.lo = N3.frac (375926737836033057963946987818666617021981451622020567068104036737656432448471788260490693771840219444308236219101819896231436138985374986616106648596179331828923484976063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03e148aebe8710f2 : q11EdgeS003G034082P08AtanPositive.hi = N3.frac (1879633689181655344280662844619181633366321724752433703735582033978575607506176130409507063821172179446140717637287402154917783723848693547932109855725224578707510246649184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P08AtanPositive_exact : atanP q11EdgeS003G034082P08AtanMagnitude = q11EdgeS003G034082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082P08AtanMagnitude q11EdgeS003G034082P08AtanReduced q11EdgeS003G034082P08AtanShifted q11EdgeS003G034082P08AtanPositive
    q11EdgeS003G034082P08AtanReduced_exact q11EdgeS003G034082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P08AtanMagnitude = N3.frac (1364663032631190394079) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (1 : Int) * 615177522025000000000 < (1364663032631190394079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749485510606190394078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082P08AtanShifted.lo = N3.frac (693852197313955425724525329584344956877767706234091425130371482371937957038917100973443060748762446570418757546297405710600000809817425019446653215293625188906768808326118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f009d6d0826bb215
  have hBridge24 : q11EdgeS003G034082P08AtanShifted.hi = N3.frac (138770439463089096035452315022786682020894833132022245329402237188401726533410470686367216177046166144284582136406026646218101982342004911319532728706374982470741397960514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13dbf01d4191845f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (138770439463089096035452315022786682020894833132022245329402237188401726533410470686367216177046166144284582136406026646218101982342004911319532728706374982470741397960514059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (375926737836033057963946987818666617021981451622020567068104036737656432448471788260490693771840219444308236219101819896231436138985374986616106648596179331828923484976063989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P08AtanShifted.hi) = N3.frac (375926737836033057963946987818666617021981451622020567068104036737656432448471788260490693771840219444308236219101819896231436138985374986616106648596179331828923484976063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (693852197313955425724525329584344956877767706234091425130371482371937957038917100973443060748762446570418757546297405710600000809817425019446653215293625188906768808326118857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1879633689181655344280662844619181633366321724752433703735582033978575607506176130409507063821172179446140717637287402154917783723848693547932109855725224578707510246649184823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P08AtanShifted.lo) = N3.frac (1879633689181655344280662844619181633366321724752433703735582033978575607506176130409507063821172179446140717637287402154917783723848693547932109855725224578707510246649184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082P08AtanPositive.lo = N3.frac (375926737836033057963946987818666617021981451622020567068104036737656432448471788260490693771840219444308236219101819896231436138985374986616106648596179331828923484976063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb2014b079641049
  have hBridge46 : q11EdgeS003G034082P08AtanPositive.hi = N3.frac (1879633689181655344280662844619181633366321724752433703735582033978575607506176130409507063821172179446140717637287402154917783723848693547932109855725224578707510246649184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03e148aebe8710f2
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (375926737836033057963946987818666617021981451622020567068104036737656432448471788260490693771840219444308236219101819896231436138985374986616106648596179331828923484976063989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (375926737836033057963946987818666617021981451622020567068104036737656432448471788260490693771840219444308236219101819896231436138985374986616106648596179331828923484976063989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P08AtanShifted.hi) = q11EdgeS003G034082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1879633689181655344280662844619181633366321724752433703735582033978575607506176130409507063821172179446140717637287402154917783723848693547932109855725224578707510246649184823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1879633689181655344280662844619181633366321724752433703735582033978575607506176130409507063821172179446140717637287402154917783723848693547932109855725224578707510246649184823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P08AtanShifted.lo) = q11EdgeS003G034082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082P08AtanValue_exact : atanI q11EdgeS003G034082P08AtanArgument = q11EdgeS003G034082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082P08AtanArgument q11EdgeS003G034082P08AtanMagnitude q11EdgeS003G034082P08AtanPositive q11EdgeS003G034082P08AtanValue
    q11EdgeS003G034082P08AtanMagnitude_exact q11EdgeS003G034082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P08AtanArgument = N3.frac (1364663032631190394079) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (1364663032631190394079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1364663032631190394079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P08AtanPositive.lo = N3.frac (375926737836033057963946987818666617021981451622020567068104036737656432448471788260490693771840219444308236219101819896231436138985374986616106648596179331828923484976063989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb2014b079641049
  have hBridge10 : q11EdgeS003G034082P08AtanPositive.hi = N3.frac (1879633689181655344280662844619181633366321724752433703735582033978575607506176130409507063821172179446140717637287402154917783723848693547932109855725224578707510246649184823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03e148aebe8710f2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1261453171980 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (375926737836033057963946987818666617021981451622020567068104036737656432448471788260490693771840219444308236219101819896231436138985374986616106648596179331828923484976063989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59442855630391449461163273168655537568574417129330249845411436835661834500454991957701410755008826606439230481037833713271421376529759911007217730291260123786796942925758464 rfl
  have hInt13 : (375926737836033057963946987818666617021981451622020567068104036737656432448471788260490693771840219444308236219101819896231436138985374986616106648596179331828923484976063989 : Int) * 1099511627776 < ((1261453171980 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 268223544220012351727157015483787137568311451679580535581866029110761158519652930986113925486814179524364526600130929394751226003713367933630967881405277476213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS003G034082P08AtanPositive.lo) = N3.frac (1261453171980) 1099511627776 := root129_rdn_cert (1261453171980 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1261453171982 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1879633689181655344280662844619181633366321724752433703735582033978575607506176130409507063821172179446140717637287402154917783723848693547932109855725224578707510246649184823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 297214484709669837472297459637821163382509037428184974969633989168989557787049464978847806775704755164032769544279072695428661439107770450333537942693493489444454360204443647 rfl
  have hInt17 : (1879633689181655344280662844619181633366321724752433703735582033978575607506176130409507063821172179446140717637287402154917783723848693547932109855725224578707510246649184823 : Int) * 1099511627776 ≤ (1261453171982 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1341117514542349168469303983624392212301920306616368952166753340563125407313490149740228874433410275489986015861564742844684575462107868772857390115789194510555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS003G034082P08AtanPositive.hi) = N3.frac (1261453171982) 1099511627776 := root129_rup_cert (1261453171982 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082P08AtanValue.lo = N3.frac (315363292995) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G034082P08AtanValue.hi = N3.frac (630726585991) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1261453171980 : Int) * 274877906944 = (315363292995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082P08AtanPositive.lo) = q11EdgeS003G034082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1261453171982 : Int) * 549755813888 = (630726585991 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082P08AtanPositive.hi) = q11EdgeS003G034082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082P08 : EV := ⟨⟨((-398947980579 : Rat) / 1099511627776), ((-199473990283 : Rat) / 549755813888)⟩, ⟨((9284710473 : Rat) / 68719476736), ((148555367579 : Rat) / 1099511627776)⟩, ⟨((315363292995 : Rat) / 274877906944), ((630726585991 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G034082P08AtU_exact : edge q11EdgeS003G034082P08U q11EdgeS003G034082Y = q11EdgeS003G034082P08 := by
  refine q11Edge082_exact q11EdgeS003G034082P08U q11EdgeS003G034082Y q11EdgeS003G034082P08LogArgument q11EdgeS003G034082P08AtanArgument q11EdgeS003G034082P08LogValue q11EdgeS003G034082P08AtanValue q11EdgeS003G034082P08
    q11EdgeS003G034082P08LogArgument_exact q11EdgeS003G034082P08AtanArgument_exact q11EdgeS003G034082P08LogValue_exact q11EdgeS003G034082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P08U = N3.frac (1364663032631190394079) (1307732443485794605000) := rfl
  have hBridge5 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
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
  have hInt17 : 0 < (1307732443485794605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1307732443485794604999 rfl
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (1364663032631190394079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1364663032631190394079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082P08LogValue.lo = N3.frac (9284710473) (34359738368) := rfl
  have hBridge25 : q11EdgeS003G034082P08LogValue.hi = N3.frac (148555367579) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (9284710473 : Int) * (68719476736 : Int) = (9284710473 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.lo) = N3.frac (9284710473) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (148555367579 : Int) * (1099511627776 : Int) = (148555367579 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.hi) = N3.frac (148555367579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082P08AtanValue.lo = N3.frac (315363292995) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G034082P08AtanValue.hi = N3.frac (630726585991) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((9284710473 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-59434766263 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.lo) - (1 : Rat)) = N3.frac (-59434766263) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (89866689227034497104771809280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1364663032631190394079 : Int) * (-59434766263 : Int) * (89866689227034497104771809280000 : Int) = (-81108428372191542955536224156777 : Int) * 1307732443485794605000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS003G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.lo) - (1 : Rat))) = N3.frac (-81108428372191542955536224156777) (89866689227034497104771809280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (315363292995 : Int) * (1123333615337931213809647616 : Int) = (606263778507212939733984375 : Int) * 261546488697158921 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082P08AtanValue.lo) = N3.frac (606263778507212939733984375) (1123333615337931213809647616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (89866689227034497104771809280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (89866689227034497104771809280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-81108428372191542955536224156777 : Int) * 1123333615337931213809647616 + (606263778507212939733984375 : Int) * 89866689227034497104771809280000) * (89866689227034497104771809280000 : Int) = (-32607326091614507776817474156777 : Int) * 89866689227034497104771809280000 * 1123333615337931213809647616 := rfl
  have hBridge57 : ((q11EdgeS003G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P08AtanValue.lo)) = N3.frac (-32607326091614507776817474156777) (89866689227034497104771809280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((148555367579 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-950956260197 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.hi) - (1 : Rat)) = N3.frac (-950956260197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (84580413390150114922138173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1364663032631190394079 : Int) * (-950956260197 : Int) * (84580413390150114922138173440000 : Int) = (-76337344349414905525272734833739 : Int) * 1307732443485794605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.hi) - (1 : Rat))) = N3.frac (-76337344349414905525272734833739) (84580413390150114922138173440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (630726585991 : Int) * (2246667230675862427619295232 : Int) = (1212527557016348309224296875 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082P08AtanValue.hi) = N3.frac (1212527557016348309224296875) (2246667230675862427619295232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (84580413390150114922138173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-76337344349414905525272734833739 : Int) * 2246667230675862427619295232 + (1212527557016348309224296875 : Int) * 84580413390150114922138173440000) * (1437867027632551953676348948480000 : Int) = (-521717217449590476026086492173563 : Int) * 84580413390150114922138173440000 * 2246667230675862427619295232 := rfl
  have hBridge77 : ((q11EdgeS003G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P08AtanValue.hi)) = N3.frac (-521717217449590476026086492173563) (1437867027632551953676348948480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (89866689227034497104771809280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-398947980579 : Int) * 89866689227034497104771809280000 ≤ (-32607326091614507776817474156777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32083523131943569905439681282048 rfl
  have hInt80 : (-32607326091614507776817474156777 : Int) * 1099511627776 < ((-398947980579 : Int)+1) * 89866689227034497104771809280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57783166095090927199332127997951 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P08AtanValue.lo))) = N3.frac (-398947980579) 1099511627776 := root129_rdn_cert (-398947980579 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1437867027632551953676348948480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-398947980566 : Int)-1) * 1437867027632551953676348948480000 < (-521717217449590476026086492173563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116813311860881656989785744474111 rfl
  have hInt84 : (-521717217449590476026086492173563 : Int) * 1099511627776 ≤ (-398947980566 : Int) * 1437867027632551953676348948480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321053715771670296686563204005888 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P08AtanValue.hi))) = N3.frac (-398947980566) 1099511627776 := root129_rup_cert (-398947980566 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082P08.g.lo = N3.frac (-398947980579) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-398947980579 : Int) * 1099511627776 = (-398947980579 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P08AtanValue.lo))) = q11EdgeS003G034082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082P08.g.hi = N3.frac (-199473990283) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-398947980566 : Int) * 549755813888 = (-199473990283 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P08AtanValue.hi))) = q11EdgeS003G034082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082P08.l.lo = N3.frac (9284710473) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9284710473 : Int) * 68719476736 = (9284710473 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.lo) = q11EdgeS003G034082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082P08.l.hi = N3.frac (148555367579) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (148555367579 : Int) * 1099511627776 = (148555367579 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P08LogValue.hi) = q11EdgeS003G034082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082P08.a.lo = N3.frac (315363292995) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (315363292995 : Int) * 274877906944 = (315363292995 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G034082P08AtanValue.lo = q11EdgeS003G034082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082P08.a.hi = N3.frac (630726585991) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (630726585991 : Int) * 549755813888 = (630726585991 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G034082P08AtanValue.hi = q11EdgeS003G034082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082P08_exact : edge (q11EdgeS003G034082X - pinnedEdge 8) q11EdgeS003G034082Y = q11EdgeS003G034082P08 := by
  rw [q11EdgeS003G034082P08U_exact]
  exact q11EdgeS003G034082P08AtU_exact

end Li2Lean.P0.Q11Data
end
