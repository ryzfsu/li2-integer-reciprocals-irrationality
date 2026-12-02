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
def q11EdgeS003G034082P02U : Rat := ((2345462365245536347829 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082P02LogArgument : Rat := ((5879637090388005111305851009275203673013241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082P02AtanArgument : Rat := ((2345462365245536347829 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082P02U_exact : q11EdgeS003G034082X - pinnedEdge 2 = q11EdgeS003G034082P02U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 32 - (16 : Int) * 1307732443485794605000) * (1307732443485794605000 : Int) = (2345462365245536347829 : Int) * 1307732443485794605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G034082X - pinnedEdge 2) = N3.frac (2345462365245536347829) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082P02U = N3.frac (2345462365245536347829) (1307732443485794605000) := rfl
  have hInt9 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2345462365245536347829 : Int) * 1307732443485794605000 = (2345462365245536347829 : Int) * 1307732443485794605000 := rfl
  have hBridge12 : (q11EdgeS003G034082X - pinnedEdge 2) = q11EdgeS003G034082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082P02LogArgument_exact : q11EdgeS003G034082P02U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082P02LogArgument := by
  have hBridge1 : q11EdgeS003G034082P02U = N3.frac (2345462365245536347829) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2345462365245536347829 : Int) * (2345462365245536347829 : Int) * (1710164143745326980421736428247106025000000 : Int) = (5501193706783185751205226009275203673013241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082P02U * q11EdgeS003G034082P02U) = N3.frac (5501193706783185751205226009275203673013241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02U ^ 2) = (q11EdgeS003G034082P02U * q11EdgeS003G034082P02U) := pow_two q11EdgeS003G034082P02U
  have hBridge8 : (q11EdgeS003G034082P02U ^ 2) = N3.frac (5501193706783185751205226009275203673013241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5501193706783185751205226009275203673013241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (5879637090388005111305851009275203673013241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082P02U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (5879637090388005111305851009275203673013241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082P02LogArgument = N3.frac (5879637090388005111305851009275203673013241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5879637090388005111305851009275203673013241 : Int) * 1710164143745326980421736428247106025000000 = (5879637090388005111305851009275203673013241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082P02U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082P02AtanArgument_exact : q11EdgeS003G034082P02U / q11EdgeS003G034082Y = q11EdgeS003G034082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G034082P02U = N3.frac (2345462365245536347829) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2345462365245536347829 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (2345462365245536347829 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082P02U / q11EdgeS003G034082Y) = N3.frac (2345462365245536347829) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082P02AtanArgument = N3.frac (2345462365245536347829) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2345462365245536347829 : Int) * 615177522025000000000 = (2345462365245536347829 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082P02U / q11EdgeS003G034082Y) = q11EdgeS003G034082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082P02LogK : Int := 2
def q11EdgeS003G034082P02LogDown : Rat := ((236261288559 : Rat) / 274877906944)
def q11EdgeS003G034082P02LogUp : Rat := ((945045154237 : Rat) / 1099511627776)
def q11EdgeS003G034082P02LogY : Rat := ((-38616618385 : Rat) / 511139195503)
theorem q11EdgeS003G034082P02LogK_exact : logRed q11EdgeS003G034082P02LogArgument = q11EdgeS003G034082P02LogK := by
  have hBridge1 : q11EdgeS003G034082P02LogArgument = N3.frac (5879637090388005111305851009275203673013241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-63936835878972915340602102230999058579639 : Int) * 5879637090388005111305851009275203673013241 + (219818309868647039062606889424023580487228 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082P02LogArgument.num = (5879637090388005111305851009275203673013241 : Int) ∧ q11EdgeS003G034082P02LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (-63936835878972915340602102230999058579639) (219818309868647039062606889424023580487228) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5879637090388005111305851009275203673013241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5879637090388005111305851009275203673013241 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5879637090388005111305851009275203673013241 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1710164143745326980421736428247106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1710164143745326980421736428247106025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1710164143745326980421736428247106025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6840656574981307921686945712988424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5879637090388005111305851009275203673013241 : Int) * 1 * (6840656574981307921686945712988424100000000 : Int) = (5879637090388005111305851009275203673013241 : Int) * 1710164143745326980421736428247106025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082P02LogArgument / pow2z (2 : Int)) = N3.frac (5879637090388005111305851009275203673013241) (6840656574981307921686945712988424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6840656574981307921686945712988424100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6840656574981307921686945712988424099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5879637090388005111305851009275203673013241 : Int) * 3 ≤ (4 : Int) * 6840656574981307921686945712988424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9723715028761216352830229824128085380960277 rfl
  have hBridge42 : (q11EdgeS003G034082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6840656574981307921686945712988424100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6840656574981307921686945712988424099999999 rfl
  have hInt45 : (2 : Int) * 6840656574981307921686945712988424100000000 ≤ (5879637090388005111305851009275203673013241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3957598121201399490543661601848762819039723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G034082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G034082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5879637090388005111305851009275203673013241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G034082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G034082P02LogDown_exact : rdn (q11EdgeS003G034082P02LogArgument / pow2z q11EdgeS003G034082P02LogK) = q11EdgeS003G034082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G034082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P02LogArgument = N3.frac (5879637090388005111305851009275203673013241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6840656574981307921686945712988424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5879637090388005111305851009275203673013241 : Int) * 1 * (6840656574981307921686945712988424100000000 : Int) = (5879637090388005111305851009275203673013241 : Int) * 1710164143745326980421736428247106025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P02LogArgument / pow2z q11EdgeS003G034082P02LogK) = N3.frac (5879637090388005111305851009275203673013241) (6840656574981307921686945712988424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6840656574981307921686945712988424100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (945045154236 : Int) * 6840656574981307921686945712988424100000000 ≤ (5879637090388005111305851009275203673013241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5942299689656083562207422401643167111382016 rfl
  have hInt18 : (5879637090388005111305851009275203673013241 : Int) * 1099511627776 < ((945045154236 : Int)+1) * 6840656574981307921686945712988424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898356885325224359479523311345256988617983 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082P02LogArgument / pow2z q11EdgeS003G034082P02LogK)) = N3.frac (945045154236) 1099511627776 := root129_rdn_cert (945045154236 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P02LogDown = N3.frac (236261288559) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (945045154236 : Int) * 274877906944 = (236261288559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082P02LogArgument / pow2z q11EdgeS003G034082P02LogK)) = q11EdgeS003G034082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P02LogUp_exact : rup (q11EdgeS003G034082P02LogArgument / pow2z q11EdgeS003G034082P02LogK) = q11EdgeS003G034082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G034082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P02LogArgument = N3.frac (5879637090388005111305851009275203673013241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6840656574981307921686945712988424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5879637090388005111305851009275203673013241 : Int) * 1 * (6840656574981307921686945712988424100000000 : Int) = (5879637090388005111305851009275203673013241 : Int) * 1710164143745326980421736428247106025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P02LogArgument / pow2z q11EdgeS003G034082P02LogK) = N3.frac (5879637090388005111305851009275203673013241) (6840656574981307921686945712988424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6840656574981307921686945712988424100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((945045154237 : Int)-1) * 6840656574981307921686945712988424100000000 < (5879637090388005111305851009275203673013241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5942299689656083562207422401643167111382015 rfl
  have hInt18 : (5879637090388005111305851009275203673013241 : Int) * 1099511627776 ≤ (945045154237 : Int) * 6840656574981307921686945712988424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 898356885325224359479523311345256988617984 rfl
  have hBridge19 : (rup (q11EdgeS003G034082P02LogArgument / pow2z q11EdgeS003G034082P02LogK)) = N3.frac (945045154237) 1099511627776 := root129_rup_cert (945045154237 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P02LogUp = N3.frac (945045154237) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (945045154237 : Int) * 1099511627776 = (945045154237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082P02LogArgument / pow2z q11EdgeS003G034082P02LogK)) = q11EdgeS003G034082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P02LogY_exact : logCoordinate q11EdgeS003G034082P02LogDown = q11EdgeS003G034082P02LogY := by
  have hBridge1 : q11EdgeS003G034082P02LogDown = N3.frac (236261288559) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((236261288559 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-38616618385 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082P02LogDown - (1 : Rat)) = N3.frac (-38616618385) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((236261288559 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (511139195503 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082P02LogDown + (1 : Rat)) = N3.frac (511139195503) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-38616618385 : Int) * 274877906944 * (511139195503 : Int) = (-38616618385 : Int) * 274877906944 * (511139195503 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082P02LogDown - (1 : Rat)) / (q11EdgeS003G034082P02LogDown + (1 : Rat))) = N3.frac (-38616618385) (511139195503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082P02LogDown = ((q11EdgeS003G034082P02LogDown - (1 : Rat)) / (q11EdgeS003G034082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082P02LogDown = N3.frac (-38616618385) (511139195503) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt23 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-38616618385 : Int) * 511139195503 = (-38616618385 : Int) * 511139195503 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082P02LogDown = q11EdgeS003G034082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082P02LogH0 : Rat := ((845188204929051752810115183508191259308433412943607848116426416013538556677184660486470704224177395638271056859917895932 : Rat) / 843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957)
def q11EdgeS003G034082P02LogH1 : Rat := ((1079981494399533405192799442901832823697985863184714209703239327697628427006176378567755028137031 : Rat) / 3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773)
def q11EdgeS003G034082P02LogH2 : Rat := ((12409184299962680286371624724531689917650821925594226119522727253133151072 : Rat) / 61792867541857656581131325800991692389406678986782017933769631903486410985)
def q11EdgeS003G034082P02LogH3 : Rat := ((6787731345946370649182217268292031941912733958319 : Rat) / 47303140501765929082103568520504017416175143558133)
def q11EdgeS003G034082P02LogH4 : Rat := ((2887317237913429089727124 : Rat) / 25865064440765951486877891)
def q11EdgeS003G034082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P02LogP1 : Rat := ((1491243215492720008225 : Rat) / 261263277179454055423009)
def q11EdgeS003G034082P02LogP2 : Rat := ((2223806327753066963563323893255244067650625 : Rat) / 68258500002548238213713663088750385881926614081)
def q11EdgeS003G034082P02LogP3 : Rat := ((3316236098831541176955757178720163703046058400796573406426390625 : Rat) / 17833439406019525708840209466375668799251566807152097527783443550789729)
def q11EdgeS003G034082P02LogP4 : Rat := ((4945314583354581086020706129553053363416811277419841040377110411837086831607062890625 : Rat) / 4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561)
def q11EdgeS003G034082P02LogP5 : Rat := ((7374666820904726425881391006000453567401937403184415824554483777150713822221982642752289576811842275390625 : Rat) / 1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049)
def q11EdgeS003G034082P02LogP6 : Rat := ((10997421863193439340679636138961854498661668836437492681283464836769879423433576621401957232648596481750743701067246465087890625 : Rat) / 318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441)
theorem q11EdgeS003G034082P02LogH6_exact : hsum (q11EdgeS003G034082P02LogY ^ 2) 6 0 = q11EdgeS003G034082P02LogH6 := by
  have hBridge1 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt2 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge6 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge8 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082P02LogH5_exact : hsum (q11EdgeS003G034082P02LogY ^ 2) 5 1 = q11EdgeS003G034082P02LogH5 := by
  have hBridge1 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt2 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge6 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge8 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1491243215492720008225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 261263277179454055423009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH6)) = q11EdgeS003G034082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 5 0 q11EdgeS003G034082P02LogH6 q11EdgeS003G034082P02LogH5 q11EdgeS003G034082P02LogH6_exact hBridge32
theorem q11EdgeS003G034082P02LogH4_exact : hsum (q11EdgeS003G034082P02LogY ^ 2) 4 2 = q11EdgeS003G034082P02LogH4 := by
  have hBridge1 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt2 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge6 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge8 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P02LogH4 = N3.frac (2887317237913429089727124) (25865064440765951486877891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2873896048973994609653099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1491243215492720008225 : Int) * (1 : Int) * (2873896048973994609653099 : Int) = (1491243215492720008225 : Int) * 261263277179454055423009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH5) = N3.frac (1491243215492720008225) (2873896048973994609653099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2873896048973994609653099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25865064440765951486877891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2873896048973994609653099 + (1491243215492720008225 : Int) * 9) * (25865064440765951486877891 : Int) = (2887317237913429089727124 : Int) * 9 * 2873896048973994609653099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH5)) = N3.frac (2887317237913429089727124) (25865064440765951486877891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25865064440765951486877891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25865064440765951486877891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2887317237913429089727124 : Int) * 25865064440765951486877891 = (2887317237913429089727124 : Int) * 25865064440765951486877891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH5)) = q11EdgeS003G034082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 4 1 q11EdgeS003G034082P02LogH5 q11EdgeS003G034082P02LogH4 q11EdgeS003G034082P02LogH5_exact hBridge32
theorem q11EdgeS003G034082P02LogH3_exact : hsum (q11EdgeS003G034082P02LogY ^ 2) 3 3 = q11EdgeS003G034082P02LogH3 := by
  have hBridge1 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt2 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge6 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge8 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P02LogH3 = N3.frac (6787731345946370649182217268292031941912733958319) (47303140501765929082103568520504017416175143558133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P02LogH4 = N3.frac (2887317237913429089727124) (25865064440765951486877891) := rfl
  have hInt19 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25865064440765951486877891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6757591500252275583157652645786288202310734794019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1491243215492720008225 : Int) * (2887317237913429089727124 : Int) * (6757591500252275583157652645786288202310734794019 : Int) = (4305692242013580860652088929391962800285594900 : Int) * 261263277179454055423009 * 25865064440765951486877891 := rfl
  have hBridge23 : ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH4) = N3.frac (4305692242013580860652088929391962800285594900) (6757591500252275583157652645786288202310734794019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6757591500252275583157652645786288202310734794019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47303140501765929082103568520504017416175143558133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6757591500252275583157652645786288202310734794019 + (4305692242013580860652088929391962800285594900 : Int) * 7) * (47303140501765929082103568520504017416175143558133 : Int) = (6787731345946370649182217268292031941912733958319 : Int) * 7 * 6757591500252275583157652645786288202310734794019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH4)) = N3.frac (6787731345946370649182217268292031941912733958319) (47303140501765929082103568520504017416175143558133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47303140501765929082103568520504017416175143558133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47303140501765929082103568520504017416175143558133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6787731345946370649182217268292031941912733958319 : Int) * 47303140501765929082103568520504017416175143558133 = (6787731345946370649182217268292031941912733958319 : Int) * 47303140501765929082103568520504017416175143558133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH4)) = q11EdgeS003G034082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 3 2 q11EdgeS003G034082P02LogH4 q11EdgeS003G034082P02LogH3 q11EdgeS003G034082P02LogH4_exact hBridge32
theorem q11EdgeS003G034082P02LogH2_exact : hsum (q11EdgeS003G034082P02LogY ^ 2) 2 4 = q11EdgeS003G034082P02LogH2 := by
  have hBridge1 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt2 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge6 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge8 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P02LogH2 = N3.frac (12409184299962680286371624724531689917650821925594226119522727253133151072) (61792867541857656581131325800991692389406678986782017933769631903486410985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P02LogH3 = N3.frac (6787731345946370649182217268292031941912733958319) (47303140501765929082103568520504017416175143558133) := rfl
  have hInt19 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47303140501765929082103568520504017416175143558133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12358573508371531316226265160198338477881335797356403586753926380697282197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1491243215492720008225 : Int) * (6787731345946370649182217268292031941912733958319 : Int) * (12358573508371531316226265160198338477881335797356403586753926380697282197 : Int) = (10122158318229794029071912866670287953897225647564506553760174487173775 : Int) * 261263277179454055423009 * 47303140501765929082103568520504017416175143558133 := rfl
  have hBridge23 : ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH3) = N3.frac (10122158318229794029071912866670287953897225647564506553760174487173775) (12358573508371531316226265160198338477881335797356403586753926380697282197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12358573508371531316226265160198338477881335797356403586753926380697282197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61792867541857656581131325800991692389406678986782017933769631903486410985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12358573508371531316226265160198338477881335797356403586753926380697282197 + (10122158318229794029071912866670287953897225647564506553760174487173775 : Int) * 5) * (61792867541857656581131325800991692389406678986782017933769631903486410985 : Int) = (12409184299962680286371624724531689917650821925594226119522727253133151072 : Int) * 5 * 12358573508371531316226265160198338477881335797356403586753926380697282197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH3)) = N3.frac (12409184299962680286371624724531689917650821925594226119522727253133151072) (61792867541857656581131325800991692389406678986782017933769631903486410985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61792867541857656581131325800991692389406678986782017933769631903486410985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61792867541857656581131325800991692389406678986782017933769631903486410985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12409184299962680286371624724531689917650821925594226119522727253133151072 : Int) * 61792867541857656581131325800991692389406678986782017933769631903486410985 = (12409184299962680286371624724531689917650821925594226119522727253133151072 : Int) * 61792867541857656581131325800991692389406678986782017933769631903486410985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH3)) = q11EdgeS003G034082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 2 3 q11EdgeS003G034082P02LogH3 q11EdgeS003G034082P02LogH2 q11EdgeS003G034082P02LogH3_exact hBridge32
theorem q11EdgeS003G034082P02LogH1_exact : hsum (q11EdgeS003G034082P02LogY ^ 2) 1 5 = q11EdgeS003G034082P02LogH1 := by
  have hBridge1 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt2 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge6 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge8 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P02LogH1 = N3.frac (1079981494399533405192799442901832823697985863184714209703239327697628427006176378567755028137031) (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P02LogH2 = N3.frac (12409184299962680286371624724531689917650821925594226119522727253133151072) (61792867541857656581131325800991692389406678986782017933769631903486410985) := rfl
  have hInt19 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61792867541857656581131325800991692389406678986782017933769631903486410985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1491243215492720008225 : Int) * (12409184299962680286371624724531689917650821925594226119522727253133151072 : Int) * (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 : Int) = (3701022379423625024121819007375639786371712910242737419154168697230829406585634866643201513440 : Int) * 261263277179454055423009 * 61792867541857656581131325800991692389406678986782017933769631903486410985 := rfl
  have hBridge23 : ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH2) = N3.frac (3701022379423625024121819007375639786371712910242737419154168697230829406585634866643201513440) (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 + (3701022379423625024121819007375639786371712910242737419154168697230829406585634866643201513440 : Int) * 3) * (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 : Int) = (1079981494399533405192799442901832823697985863184714209703239327697628427006176378567755028137031 : Int) * 3 * 3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH2)) = N3.frac (1079981494399533405192799442901832823697985863184714209703239327697628427006176378567755028137031) (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1079981494399533405192799442901832823697985863184714209703239327697628427006176378567755028137031 : Int) * 3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 = (1079981494399533405192799442901832823697985863184714209703239327697628427006176378567755028137031 : Int) * 3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH2)) = q11EdgeS003G034082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 1 4 q11EdgeS003G034082P02LogH2 q11EdgeS003G034082P02LogH1 q11EdgeS003G034082P02LogH2_exact hBridge32
theorem q11EdgeS003G034082P02LogH0_exact : hsum (q11EdgeS003G034082P02LogY ^ 2) 0 6 = q11EdgeS003G034082P02LogH0 := by
  have hBridge1 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt2 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge6 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge8 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P02LogH0 = N3.frac (845188204929051752810115183508191259308433412943607848116426416013538556677184660486470704224177395638271056859917895932) (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P02LogH1 = N3.frac (1079981494399533405192799442901832823697985863184714209703239327697628427006176378567755028137031) (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773) := rfl
  have hInt19 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1491243215492720008225 : Int) * (1079981494399533405192799442901832823697985863184714209703239327697628427006176378567755028137031 : Int) * (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 : Int) = (1610515076380993180462993826925896508621279114400169926358348921049504419716402236499913140865186540178128020747079975 : Int) * 261263277179454055423009 * 3228841416060329340506032871683371551734842450823414416852255477001192792798772231103335479870773 := rfl
  have hBridge23 : ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH1) = N3.frac (1610515076380993180462993826925896508621279114400169926358348921049504419716402236499913140865186540178128020747079975) (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 + (1610515076380993180462993826925896508621279114400169926358348921049504419716402236499913140865186540178128020747079975 : Int) * 1) * (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 : Int) = (845188204929051752810115183508191259308433412943607848116426416013538556677184660486470704224177395638271056859917895932 : Int) * 1 * 843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH1)) = N3.frac (845188204929051752810115183508191259308433412943607848116426416013538556677184660486470704224177395638271056859917895932) (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (845188204929051752810115183508191259308433412943607848116426416013538556677184660486470704224177395638271056859917895932 : Int) * 843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 = (845188204929051752810115183508191259308433412943607848116426416013538556677184660486470704224177395638271056859917895932 : Int) * 843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P02LogY ^ 2) * q11EdgeS003G034082P02LogH1)) = q11EdgeS003G034082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 0 5 q11EdgeS003G034082P02LogH1 q11EdgeS003G034082P02LogH0 q11EdgeS003G034082P02LogH1_exact hBridge32
theorem q11EdgeS003G034082P02LogP0_exact : (q11EdgeS003G034082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P02LogP0 := by
  have hBridge1 : q11EdgeS003G034082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082P02LogP1_exact : (q11EdgeS003G034082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P02LogP1 := by
  have hBridge1 : q11EdgeS003G034082P02LogP1 = N3.frac (1491243215492720008225) (261263277179454055423009) := rfl
  have hBridge2 : q11EdgeS003G034082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt4 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge8 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge10 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1491243215492720008225 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 1 * 261263277179454055423009 := rfl
  have hBridge15 : (q11EdgeS003G034082P02LogP0 * (q11EdgeS003G034082P02LogY ^ 2)) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1491243215492720008225 : Int) * 261263277179454055423009 = (1491243215492720008225 : Int) * 261263277179454055423009 := rfl
  have hBridge19 : (q11EdgeS003G034082P02LogP0 * (q11EdgeS003G034082P02LogY ^ 2)) = q11EdgeS003G034082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 0 q11EdgeS003G034082P02LogP0 q11EdgeS003G034082P02LogP1 q11EdgeS003G034082P02LogP0_exact hBridge19
theorem q11EdgeS003G034082P02LogP2_exact : (q11EdgeS003G034082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P02LogP2 := by
  have hBridge1 : q11EdgeS003G034082P02LogP2 = N3.frac (2223806327753066963563323893255244067650625) (68258500002548238213713663088750385881926614081) := rfl
  have hBridge2 : q11EdgeS003G034082P02LogP1 = N3.frac (1491243215492720008225) (261263277179454055423009) := rfl
  have hBridge3 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt4 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge8 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge10 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge9.trans hBridge8
  have hInt11 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68258500002548238213713663088750385881926614081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1491243215492720008225 : Int) * (1491243215492720008225 : Int) * (68258500002548238213713663088750385881926614081 : Int) = (2223806327753066963563323893255244067650625 : Int) * 261263277179454055423009 * 261263277179454055423009 := rfl
  have hBridge15 : (q11EdgeS003G034082P02LogP1 * (q11EdgeS003G034082P02LogY ^ 2)) = N3.frac (2223806327753066963563323893255244067650625) (68258500002548238213713663088750385881926614081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68258500002548238213713663088750385881926614081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68258500002548238213713663088750385881926614081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2223806327753066963563323893255244067650625 : Int) * 68258500002548238213713663088750385881926614081 = (2223806327753066963563323893255244067650625 : Int) * 68258500002548238213713663088750385881926614081 := rfl
  have hBridge19 : (q11EdgeS003G034082P02LogP1 * (q11EdgeS003G034082P02LogY ^ 2)) = q11EdgeS003G034082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 1 q11EdgeS003G034082P02LogP1 q11EdgeS003G034082P02LogP2 q11EdgeS003G034082P02LogP1_exact hBridge19
theorem q11EdgeS003G034082P02LogP3_exact : (q11EdgeS003G034082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P02LogP3 := by
  have hBridge1 : q11EdgeS003G034082P02LogP3 = N3.frac (3316236098831541176955757178720163703046058400796573406426390625) (17833439406019525708840209466375668799251566807152097527783443550789729) := rfl
  have hBridge2 : q11EdgeS003G034082P02LogP2 = N3.frac (2223806327753066963563323893255244067650625) (68258500002548238213713663088750385881926614081) := rfl
  have hBridge3 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt4 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge8 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge10 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge9.trans hBridge8
  have hInt11 : (68258500002548238213713663088750385881926614081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17833439406019525708840209466375668799251566807152097527783443550789729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2223806327753066963563323893255244067650625 : Int) * (1491243215492720008225 : Int) * (17833439406019525708840209466375668799251566807152097527783443550789729 : Int) = (3316236098831541176955757178720163703046058400796573406426390625 : Int) * 68258500002548238213713663088750385881926614081 * 261263277179454055423009 := rfl
  have hBridge15 : (q11EdgeS003G034082P02LogP2 * (q11EdgeS003G034082P02LogY ^ 2)) = N3.frac (3316236098831541176955757178720163703046058400796573406426390625) (17833439406019525708840209466375668799251566807152097527783443550789729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17833439406019525708840209466375668799251566807152097527783443550789729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17833439406019525708840209466375668799251566807152097527783443550789729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3316236098831541176955757178720163703046058400796573406426390625 : Int) * 17833439406019525708840209466375668799251566807152097527783443550789729 = (3316236098831541176955757178720163703046058400796573406426390625 : Int) * 17833439406019525708840209466375668799251566807152097527783443550789729 := rfl
  have hBridge19 : (q11EdgeS003G034082P02LogP2 * (q11EdgeS003G034082P02LogY ^ 2)) = q11EdgeS003G034082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 2 q11EdgeS003G034082P02LogP2 q11EdgeS003G034082P02LogP3 q11EdgeS003G034082P02LogP2_exact hBridge19
theorem q11EdgeS003G034082P02LogP4_exact : (q11EdgeS003G034082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P02LogP4 := by
  have hBridge1 : q11EdgeS003G034082P02LogP4 = N3.frac (4945314583354581086020706129553053363416811277419841040377110411837086831607062890625) (4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561) := rfl
  have hBridge2 : q11EdgeS003G034082P02LogP3 = N3.frac (3316236098831541176955757178720163703046058400796573406426390625) (17833439406019525708840209466375668799251566807152097527783443550789729) := rfl
  have hBridge3 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt4 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge8 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge10 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge9.trans hBridge8
  have hInt11 : (17833439406019525708840209466375668799251566807152097527783443550789729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3316236098831541176955757178720163703046058400796573406426390625 : Int) * (1491243215492720008225 : Int) * (4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561 : Int) = (4945314583354581086020706129553053363416811277419841040377110411837086831607062890625 : Int) * 17833439406019525708840209466375668799251566807152097527783443550789729 * 261263277179454055423009 := rfl
  have hBridge15 : (q11EdgeS003G034082P02LogP3 * (q11EdgeS003G034082P02LogY ^ 2)) = N3.frac (4945314583354581086020706129553053363416811277419841040377110411837086831607062890625) (4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4945314583354581086020706129553053363416811277419841040377110411837086831607062890625 : Int) * 4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561 = (4945314583354581086020706129553053363416811277419841040377110411837086831607062890625 : Int) * 4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561 := rfl
  have hBridge19 : (q11EdgeS003G034082P02LogP3 * (q11EdgeS003G034082P02LogY ^ 2)) = q11EdgeS003G034082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 3 q11EdgeS003G034082P02LogP3 q11EdgeS003G034082P02LogP4 q11EdgeS003G034082P02LogP3_exact hBridge19
theorem q11EdgeS003G034082P02LogP5_exact : (q11EdgeS003G034082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P02LogP5 := by
  have hBridge1 : q11EdgeS003G034082P02LogP5 = N3.frac (7374666820904726425881391006000453567401937403184415824554483777150713822221982642752289576811842275390625) (1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049) := rfl
  have hBridge2 : q11EdgeS003G034082P02LogP4 = N3.frac (4945314583354581086020706129553053363416811277419841040377110411837086831607062890625) (4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561) := rfl
  have hBridge3 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt4 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge8 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge10 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge9.trans hBridge8
  have hInt11 : (4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4945314583354581086020706129553053363416811277419841040377110411837086831607062890625 : Int) * (1491243215492720008225 : Int) * (1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049 : Int) = (7374666820904726425881391006000453567401937403184415824554483777150713822221982642752289576811842275390625 : Int) * 4659222822597877836228041661880767029920407576945763949281753935066656266664894994377107474561 * 261263277179454055423009 := rfl
  have hBridge15 : (q11EdgeS003G034082P02LogP4 * (q11EdgeS003G034082P02LogY ^ 2)) = N3.frac (7374666820904726425881391006000453567401937403184415824554483777150713822221982642752289576811842275390625) (1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7374666820904726425881391006000453567401937403184415824554483777150713822221982642752289576811842275390625 : Int) * 1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049 = (7374666820904726425881391006000453567401937403184415824554483777150713822221982642752289576811842275390625 : Int) * 1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049 := rfl
  have hBridge19 : (q11EdgeS003G034082P02LogP4 * (q11EdgeS003G034082P02LogY ^ 2)) = q11EdgeS003G034082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 4 q11EdgeS003G034082P02LogP4 q11EdgeS003G034082P02LogP5 q11EdgeS003G034082P02LogP4_exact hBridge19
theorem q11EdgeS003G034082P02LogP6_exact : (q11EdgeS003G034082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P02LogP6 := by
  have hBridge1 : q11EdgeS003G034082P02LogP6 = N3.frac (10997421863193439340679636138961854498661668836437492681283464836769879423433576621401957232648596481750743701067246465087890625) (318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441) := rfl
  have hBridge2 : q11EdgeS003G034082P02LogP5 = N3.frac (7374666820904726425881391006000453567401937403184415824554483777150713822221982642752289576811842275390625) (1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049) := rfl
  have hBridge3 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hInt4 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge8 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge10 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge9.trans hBridge8
  have hInt11 : (1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7374666820904726425881391006000453567401937403184415824554483777150713822221982642752289576811842275390625 : Int) * (1491243215492720008225 : Int) * (318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441 : Int) = (10997421863193439340679636138961854498661668836437492681283464836769879423433576621401957232648596481750743701067246465087890625 : Int) * 1217283823741227647373235482945548864068992978108524788153056373870835573243099939754647606180825698554246650561574049 * 261263277179454055423009 := rfl
  have hBridge15 : (q11EdgeS003G034082P02LogP5 * (q11EdgeS003G034082P02LogY ^ 2)) = N3.frac (10997421863193439340679636138961854498661668836437492681283464836769879423433576621401957232648596481750743701067246465087890625) (318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10997421863193439340679636138961854498661668836437492681283464836769879423433576621401957232648596481750743701067246465087890625 : Int) * 318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441 = (10997421863193439340679636138961854498661668836437492681283464836769879423433576621401957232648596481750743701067246465087890625 : Int) * 318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441 := rfl
  have hBridge19 : (q11EdgeS003G034082P02LogP5 * (q11EdgeS003G034082P02LogY ^ 2)) = q11EdgeS003G034082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02LogY ^ 2) 5 q11EdgeS003G034082P02LogP5 q11EdgeS003G034082P02LogP6 q11EdgeS003G034082P02LogP5_exact hBridge19
def q11EdgeS003G034082P02LogPositive : QI := ⟨((1357793159073 : Rat) / 1099511627776), ((1357793159075 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082P02LogPositive_exact : logPos q11EdgeS003G034082P02LogArgument q11EdgeS003G034082P02LogK = q11EdgeS003G034082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082P02LogArgument q11EdgeS003G034082P02LogK q11EdgeS003G034082P02LogDown q11EdgeS003G034082P02LogUp q11EdgeS003G034082P02LogY q11EdgeS003G034082P02LogH0 q11EdgeS003G034082P02LogP6 q11EdgeS003G034082P02LogPositive
    q11EdgeS003G034082P02LogDown_exact q11EdgeS003G034082P02LogUp_exact q11EdgeS003G034082P02LogY_exact q11EdgeS003G034082P02LogH0_exact q11EdgeS003G034082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P02LogDown = N3.frac (236261288559) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G034082P02LogUp = N3.frac (945045154237) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P02LogY = N3.frac (-38616618385) (511139195503) := rfl
  have hBridge7 : q11EdgeS003G034082P02LogH0 = N3.frac (845188204929051752810115183508191259308433412943607848116426416013538556677184660486470704224177395638271056859917895932) (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957) := rfl
  have hBridge8 : q11EdgeS003G034082P02LogP6 = N3.frac (10997421863193439340679636138961854498661668836437492681283464836769879423433576621401957232648596481750743701067246465087890625) (318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (236261288559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236261288558 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (511139195503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511139195502 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-38616618385 : Int) * 1 < (0 : Int) * 511139195503 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38616618384 rfl
  have hBridge16 : q11EdgeS003G034082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G034082P02LogY) = N3.frac (38616618385) (511139195503) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-38616618385) (511139195503))
  have hInt18 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-38616618385 : Int) * (845188204929051752810115183508191259308433412943607848116426416013538556677184660486470704224177395638271056859917895932 : Int) * (431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371 : Int) = (-32638310373248367538183569409430067382306352119826423795803079957128071436686533670181827640507265977906276903950085789638187909820 : Int) * 511139195503 * 843577689852670759629652189681265362799812133829207678190068067092489052257468258249970791083312209098092928839170815957 := rfl
  have hBridge22 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogH0) = N3.frac (-32638310373248367538183569409430067382306352119826423795803079957128071436686533670181827640507265977906276903950085789638187909820) (431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-32638310373248367538183569409430067382306352119826423795803079957128071436686533670181827640507265977906276903950085789638187909820 : Int) * (431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371 : Int) = (-65276620746496735076367138818860134764612704239652847591606159914256142873373067340363655281014531955812553807900171579276375819640 : Int) * 1 * 431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogH0)) = N3.frac (-65276620746496735076367138818860134764612704239652847591606159914256142873373067340363655281014531955812553807900171579276375819640) (431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162558396258724872794543307611323126906782412283891659822237223513514439383533816313952851999086500287639038230023689583907322808097597481517503182395823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38616618385 : Int) * (10997421863193439340679636138961854498661668836437492681283464836769879423433576621401957232648596481750743701067246465087890625 : Int) * (162558396258724872794543307611323126906782412283891659822237223513514439383533816313952851999086500287639038230023689583907322808097597481517503182395823 : Int) = (424683243309796724454671515318944765246713158683953637779353993612108749757198254784337006145281513141622086194056373965039297750244140625 : Int) * 511139195503 * 318031561048170053926922529363221880562459715813760716917659939782022565640219521410253879532225657010962606288702823153074384683219571893441 := rfl
  have hBridge32 : ((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) = N3.frac (424683243309796724454671515318944765246713158683953637779353993612108749757198254784337006145281513141622086194056373965039297750244140625) (162558396258724872794543307611323126906782412283891659822237223513514439383533816313952851999086500287639038230023689583907322808097597481517503182395823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (511139195503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-38616618385 : Int) * (-38616618385 : Int) * (261263277179454055423009 : Int) = (1491243215492720008225 : Int) * 511139195503 * 511139195503 := rfl
  have hBridge37 : (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) = N3.frac (1491243215492720008225) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G034082P02LogY ^ 2) = (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogY) := pow_two q11EdgeS003G034082P02LogY
  have hBridge39 : (q11EdgeS003G034082P02LogY ^ 2) = N3.frac (1491243215492720008225) (261263277179454055423009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 261263277179454055423009 - (1491243215492720008225 : Int) * 1) * (261263277179454055423009 : Int) = (259772033963961335414784 : Int) * 1 * 261263277179454055423009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2)) = N3.frac (259772033963961335414784) (261263277179454055423009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (162558396258724872794543307611323126906782412283891659822237223513514439383533816313952851999086500287639038230023689583907322808097597481517503182395823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (261263277179454055423009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (161630542531407146808729687711813436493211763204837376957518388635411367893429881521512030289723767069382283837830004493507083448980568225796689911349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (259772033963961335414784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (424683243309796724454671515318944765246713158683953637779353993612108749757198254784337006145281513141622086194056373965039297750244140625 : Int) * 261263277179454055423009 * (161630542531407146808729687711813436493211763204837376957518388635411367893429881521512030289723767069382283837830004493507083448980568225796689911349248 : Int) = (424683243309796724454671515318944765246713158683953637779353993612108749757198254784337006145281513141622086194056373965039297750244140625 : Int) * 162558396258724872794543307611323126906782412283891659822237223513514439383533816313952851999086500287639038230023689583907322808097597481517503182395823 * (259772033963961335414784 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) / ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2))) = N3.frac (424683243309796724454671515318944765246713158683953637779353993612108749757198254784337006145281513141622086194056373965039297750244140625) (161630542531407146808729687711813436493211763204837376957518388635411367893429881521512030289723767069382283837830004493507083448980568225796689911349248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (161630542531407146808729687711813436493211763204837376957518388635411367893429881521512030289723767069382283837830004493507083448980568225796689911349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (80815271265703573404364843855906718246605881602418688478759194317705683946714940760756015144861883534691141918915002246753541724490284112898344955674624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (424683243309796724454671515318944765246713158683953637779353993612108749757198254784337006145281513141622086194056373965039297750244140625 : Int) * (80815271265703573404364843855906718246605881602418688478759194317705683946714940760756015144861883534691141918915002246753541724490284112898344955674624 : Int) = (424683243309796724454671515318944765246713158683953637779353993612108749757198254784337006145281513141622086194056373965039297750244140625 : Int) * 1 * 161630542531407146808729687711813436493211763204837376957518388635411367893429881521512030289723767069382283837830004493507083448980568225796689911349248 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) / ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2)))) = N3.frac (424683243309796724454671515318944765246713158683953637779353993612108749757198254784337006145281513141622086194056373965039297750244140625) (80815271265703573404364843855906718246605881602418688478759194317705683946714940760756015144861883534691141918915002246753541724490284112898344955674624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G034082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G034082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G034082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G034082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((945045154237 : Int) * 274877906944 - (236261288559 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G034082P02LogUp - q11EdgeS003G034082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (945045154236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (236261288559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (945045154236 : Int) = (1 : Int) * 1099511627776 * (236261288559 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G034082P02LogUp - q11EdgeS003G034082P02LogDown) / q11EdgeS003G034082P02LogDown) = N3.frac (1) (945045154236) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (80815271265703573404364843855906718246605881602418688478759194317705683946714940760756015144861883534691141918915002246753541724490284112898344955674624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-65276620746496735076367138818860134764612704239652847591606159914256142873373067340363655281014531955812553807900171579276375819640 : Int) * 80815271265703573404364843855906718246605881602418688478759194317705683946714940760756015144861883534691141918915002246753541724490284112898344955674624 - (424683243309796724454671515318944765246713158683953637779353993612108749757198254784337006145281513141622086194056373965039297750244140625 : Int) * 431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371) * (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 : Int) = (-2826173423602026935963819410116617662175376114870837775428276112047960257032722683870265180082080875611229566730482553598574506436436334997857954292077335 : Int) * 431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371 * 80815271265703573404364843855906718246605881602418688478759194317705683946714940760756015144861883534691141918915002246753541724490284112898344955674624 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) / ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2))))) = N3.frac (-2826173423602026935963819410116617662175376114870837775428276112047960257032722683870265180082080875611229566730482553598574506436436334997857954292077335) (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G034082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2826173423602026935963819410116617662175376114870837775428276112047960257032722683870265180082080875611229566730482553598574506436436334997857954292077335 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144) * (8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000 : Int) = (10992824528832629114831567350363880911212836894338497418775520981827699288042347490985654812073962819143790862824520071719001703344085074621532966306596840627255344568573 : Int) * 18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) / ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2))))) + ((q11EdgeS003G034082P02LogK : Rat) * L2.lo)) = N3.frac (10992824528832629114831567350363880911212836894338497418775520981827699288042347490985654812073962819143790862824520071719001703344085074621532966306596840627255344568573) (8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (80815271265703573404364843855906718246605881602418688478759194317705683946714940760756015144861883534691141918915002246753541724490284112898344955674624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-65276620746496735076367138818860134764612704239652847591606159914256142873373067340363655281014531955812553807900171579276375819640 : Int) * 80815271265703573404364843855906718246605881602418688478759194317705683946714940760756015144861883534691141918915002246753541724490284112898344955674624 + (424683243309796724454671515318944765246713158683953637779353993612108749757198254784337006145281513141622086194056373965039297750244140625 : Int) * 431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371) * (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 : Int) = (-2826173423601830732305410284029919603935298762389293793948964125467306195487673889627877354488370511914390446671411124194752852391664486842297341499108585 : Int) * 431185621735573378673032310457384335532555397724998983433981910938465082464717251545448712827572688406976936858386798541857055041371 * 80815271265703573404364843855906718246605881602418688478759194317705683946714940760756015144861883534691141918915002246753541724490284112898344955674624 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) / ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2))))) = N3.frac (-2826173423601830732305410284029919603935298762389293793948964125467306195487673889627877354488370511914390446671411124194752852391664486842297341499108585) (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (945045154236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2826173423601830732305410284029919603935298762389293793948964125467306195487673889627877354488370511914390446671411124194752852391664486842297341499108585 : Int) * 945045154236 + (1 : Int) * 18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144) * (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 : Int) = (-2826173423582076832104239996870358028995930394145933621399234595488829415940620106186555715349440296669166762577856305186400550705740043764862030864411881 : Int) * 18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 * 945045154236 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) / ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2))))) + ((q11EdgeS003G034082P02LogUp - q11EdgeS003G034082P02LogDown) / q11EdgeS003G034082P02LogDown)) = N3.frac (-2826173423582076832104239996870358028995930394145933621399234595488829415940620106186555715349440296669166762577856305186400550705740043764862030864411881) (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G034082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2826173423582076832104239996870358028995930394145933621399234595488829415940620106186555715349440296669166762577856305186400550705740043764862030864411881 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144) * (8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000 : Int) = (10992824528842142065679629898319877750780146406756449507064292341204343553774773812710779882033614232857976617194996049905228196844429838506552297144027778041500490065667 : Int) * 18668327662377525456408278930714451914965958650158717038593373887390012991691151315734639498463095096513653783269365519000068138357255630079517684760838144 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) / ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2))))) + ((q11EdgeS003G034082P02LogUp - q11EdgeS003G034082P02LogDown) / q11EdgeS003G034082P02LogDown)) + ((q11EdgeS003G034082P02LogK : Rat) * L2.hi)) = N3.frac (10992824528842142065679629898319877750780146406756449507064292341204343553774773812710779882033614232857976617194996049905228196844429838506552297144027778041500490065667) (8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1357793159073 : Int) * 8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000 ≤ (10992824528832629114831567350363880911212836894338497418775520981827699288042347490985654812073962819143790862824520071719001703344085074621532966306596840627255344568573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5761734638184093495419355470997167104355307126174900338861573473723152272949996004559845994975165778534719822149059801890960532832559231567280479996372777787459683483648 rfl
  have hInt115 : (10992824528832629114831567350363880911212836894338497418775520981827699288042347490985654812073962819143790862824520071719001703344085074621532966306596840627255344568573 : Int) * 1099511627776 < ((1357793159073 : Int)+1) * 8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3140017672748793322707456000328922714106091308539758893560956646835592630467186591520285296635120503295902747540388325378816831114954172363153596675627222212540316516351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) / ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2))))) + ((q11EdgeS003G034082P02LogK : Rat) * L2.lo))) = N3.frac (1357793159073) 1099511627776 := root129_rdn_cert (1357793159073 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1357793159075 : Int)-1) * 8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000 < (10992824528842142065679629898319877750780146406756449507064292341204343553774773812710779882033614232857976617194996049905228196844429838506552297144027778041500490065667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7319582399157538436252690693035082801365294930225704797741460645120769235513351517001919237788868307016646183903371606201938525301027977926809629642633113603240301166591 rfl
  have hInt119 : (10992824528842142065679629898319877750780146406756449507064292341204343553774773812710779882033614232857976617194996049905228196844429838506552297144027778041500490065667 : Int) * 1099511627776 ≤ (1357793159075 : Int) * 8901752310932886818126811471326089818461398434714659232422530120558744903417182596080131291610286281830622569689448127269777363947513403930434076672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1582169911775348381874120778291007017096103504488954434681069475437975667903831079078212053821417974813976385786076521067838838646485426003624447029366886396759698833408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) / ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2))))) + ((q11EdgeS003G034082P02LogUp - q11EdgeS003G034082P02LogDown) / q11EdgeS003G034082P02LogDown)) + ((q11EdgeS003G034082P02LogK : Rat) * L2.hi))) = N3.frac (1357793159075) 1099511627776 := root129_rup_cert (1357793159075 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G034082P02LogPositive.lo = N3.frac (1357793159073) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G034082P02LogPositive.hi = N3.frac (1357793159075) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1357793159073 : Int) * 1099511627776 = (1357793159073 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) / ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2))))) + ((q11EdgeS003G034082P02LogK : Rat) * L2.lo))) = q11EdgeS003G034082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1357793159075 : Int) * 1099511627776 = (1357793159075 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G034082P02LogY * q11EdgeS003G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P02LogY) * q11EdgeS003G034082P02LogP6) / ((1 : Rat) - (q11EdgeS003G034082P02LogY ^ 2))))) + ((q11EdgeS003G034082P02LogUp - q11EdgeS003G034082P02LogDown) / q11EdgeS003G034082P02LogDown)) + ((q11EdgeS003G034082P02LogK : Rat) * L2.hi))) = q11EdgeS003G034082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G034082P02LogValue : QI := ⟨((1357793159073 : Rat) / 1099511627776), ((1357793159075 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082P02LogValue_exact : logI q11EdgeS003G034082P02LogArgument = q11EdgeS003G034082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082P02LogArgument q11EdgeS003G034082P02LogK q11EdgeS003G034082P02LogPositive q11EdgeS003G034082P02LogValue q11EdgeS003G034082P02LogK_exact q11EdgeS003G034082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P02LogArgument = N3.frac (5879637090388005111305851009275203673013241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (5879637090388005111305851009275203673013241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5879637090388005111305851009275203673013240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P02LogPositive.lo = N3.frac (1357793159073) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G034082P02LogPositive.hi = N3.frac (1357793159075) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G034082P02LogValue.lo = N3.frac (1357793159073) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G034082P02LogValue.hi = N3.frac (1357793159075) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1357793159073 : Int) * 1099511627776 = (1357793159073 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G034082P02LogPositive.lo = q11EdgeS003G034082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1357793159075 : Int) * 1099511627776 = (1357793159075 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G034082P02LogPositive.hi = q11EdgeS003G034082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082P02AtanMagnitude : Rat := ((2345462365245536347829 : Rat) / 615177522025000000000)
def q11EdgeS003G034082P02AtanReduced : Rat := ((615177522025000000000 : Rat) / 2345462365245536347829)
def q11EdgeS003G034082P02AtanRatio : Rat := ((115247722854463652171 : Rat) / 9997026983007145391316)
def q11EdgeS003G034082P02AtanDown : Rat := ((6337694775 : Rat) / 549755813888)
def q11EdgeS003G034082P02AtanUp : Rat := ((12675389551 : Rat) / 1099511627776)
def q11EdgeS003G034082P02AtanIndex : Nat := 1
theorem q11EdgeS003G034082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082P02AtanArgument = q11EdgeS003G034082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082P02AtanArgument = N3.frac (2345462365245536347829) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (2345462365245536347829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2345462365245536347829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082P02AtanMagnitude = N3.frac (2345462365245536347829) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2345462365245536347829 : Int) * 615177522025000000000 = (2345462365245536347829 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082P02AtanArgument = q11EdgeS003G034082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082P02AtanMagnitude = q11EdgeS003G034082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G034082P02AtanMagnitude = N3.frac (2345462365245536347829) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (1 : Int) * 615177522025000000000 < (2345462365245536347829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1730284843220536347828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2345462365245536347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2345462365245536347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 615177522025000000000 * (2345462365245536347829 : Int) = (615177522025000000000 : Int) * 1 * (2345462365245536347829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082P02AtanMagnitude) = N3.frac (615177522025000000000) (2345462365245536347829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082P02AtanReduced = N3.frac (615177522025000000000) (2345462365245536347829) := rfl
  have hInt14 : (2345462365245536347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345462365245536347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615177522025000000000 : Int) * 2345462365245536347829 = (615177522025000000000 : Int) * 2345462365245536347829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082P02AtanMagnitude) = q11EdgeS003G034082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082P02AtanIndex_exact : atIdx q11EdgeS003G034082P02AtanReduced = q11EdgeS003G034082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G034082P02AtanReduced = N3.frac (615177522025000000000) (2345462365245536347829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2345462365245536347829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2345462365245536347828 rfl
  have hInt12 : (1 : Int) * 2345462365245536347829 ≤ (615177522025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2575957810954463652171 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2345462365245536347829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2345462365245536347828 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (615177522025000000000 : Int) * 8 < (3 : Int) * 2345462365245536347829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2114966919536609043486 rfl
  have hBridge25 : q11EdgeS003G034082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G034082P02AtanIndex]
theorem q11EdgeS003G034082P02AtanRatio_exact : (q11EdgeS003G034082P02AtanReduced - (q11EdgeS003G034082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082P02AtanReduced * ((q11EdgeS003G034082P02AtanIndex : Rat) / 4)) = q11EdgeS003G034082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G034082P02AtanReduced = N3.frac (615177522025000000000) (2345462365245536347829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G034082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G034082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2345462365245536347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9381849460982145391316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((615177522025000000000 : Int) * 4 - (1 : Int) * 2345462365245536347829) * (9381849460982145391316 : Int) = (115247722854463652171 : Int) * 2345462365245536347829 * 4 := rfl
  have hBridge16 : (q11EdgeS003G034082P02AtanReduced - ((q11EdgeS003G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (115247722854463652171) (9381849460982145391316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2345462365245536347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2345462365245536347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615177522025000000000 : Int) * (1 : Int) * (2345462365245536347829 : Int) = (153794380506250000000 : Int) * 2345462365245536347829 * 4 := rfl
  have hBridge22 : (q11EdgeS003G034082P02AtanReduced * ((q11EdgeS003G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (153794380506250000000) (2345462365245536347829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2345462365245536347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2345462365245536347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2345462365245536347829 + (153794380506250000000 : Int) * 1) * (2345462365245536347829 : Int) = (2499256745751786347829 : Int) * 1 * 2345462365245536347829 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082P02AtanReduced * ((q11EdgeS003G034082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2499256745751786347829) (2345462365245536347829) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9381849460982145391316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2345462365245536347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9997026983007145391316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2499256745751786347829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (115247722854463652171 : Int) * 2345462365245536347829 * (9997026983007145391316 : Int) = (115247722854463652171 : Int) * 9381849460982145391316 * (2499256745751786347829 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P02AtanReduced - ((q11EdgeS003G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P02AtanReduced * ((q11EdgeS003G034082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (115247722854463652171) (9997026983007145391316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082P02AtanRatio = N3.frac (115247722854463652171) (9997026983007145391316) := rfl
  have hInt35 : (9997026983007145391316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9997026983007145391316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (115247722854463652171 : Int) * 9997026983007145391316 = (115247722854463652171 : Int) * 9997026983007145391316 := rfl
  have hBridge38 : ((q11EdgeS003G034082P02AtanReduced - ((q11EdgeS003G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P02AtanReduced * ((q11EdgeS003G034082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082P02AtanDown_exact : rdn q11EdgeS003G034082P02AtanRatio = q11EdgeS003G034082P02AtanDown := by
  have hBridge1 : q11EdgeS003G034082P02AtanRatio = N3.frac (115247722854463652171) (9997026983007145391316) := rfl
  have hInt2 : 0 < (9997026983007145391316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12675389550 : Int) * 9997026983007145391316 ≤ (115247722854463652171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1711849077544599153896 rfl
  have hInt4 : (115247722854463652171 : Int) * 1099511627776 < ((12675389550 : Int)+1) * 9997026983007145391316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8285177905462546237419 rfl
  have hBridge5 : (rdn q11EdgeS003G034082P02AtanRatio) = N3.frac (12675389550) 1099511627776 := root129_rdn_cert (12675389550 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12675389550 : Int) * 549755813888 = (6337694775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082P02AtanRatio) = q11EdgeS003G034082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082P02AtanUp_exact : rup q11EdgeS003G034082P02AtanRatio = q11EdgeS003G034082P02AtanUp := by
  have hBridge1 : q11EdgeS003G034082P02AtanRatio = N3.frac (115247722854463652171) (9997026983007145391316) := rfl
  have hInt2 : 0 < (9997026983007145391316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12675389551 : Int)-1) * 9997026983007145391316 < (115247722854463652171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1711849077544599153895 rfl
  have hInt4 : (115247722854463652171 : Int) * 1099511627776 ≤ (12675389551 : Int) * 9997026983007145391316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8285177905462546237420 rfl
  have hBridge5 : (rup q11EdgeS003G034082P02AtanRatio) = N3.frac (12675389551) 1099511627776 := root129_rup_cert (12675389551 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P02AtanUp = N3.frac (12675389551) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12675389551 : Int) * 1099511627776 = (12675389551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082P02AtanRatio) = q11EdgeS003G034082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082P02AtanH0 : Rat := ((194164485393621932923603192790346459683873031468715495438264191741398074719903418125701485484553221717161795846731764873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS003G034082P02AtanH1 : Rat := ((642413625599886711005760195447839580212957516353910721867198963846273049221834701952485522386517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS003G034082P02AtanH2 : Rat := ((2125536103338951212243352300462335394138064943640970954271143720670961293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G034082P02AtanH3 : Rat := ((1004678526432591317936759887942829203763536237671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G034082P02AtanH4 : Rat := ((3324184506564680669736359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G034082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P02AtanP1 : Rat := ((40166375061062300625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G034082P02AtanP2 : Rat := ((1613337685545927534261573307617875390625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G034082P02AtanP3 : Rat := ((64801926577783915828422845905315116338353544101133056640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G034082P02AtanP4 : Rat := ((2602858487602690153904686601804953192303337254154541605361166092089996337890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G034082P02AtanP5 : Rat := ((104547390243919031184871658042028917655326677344321441677985257407804962272097343673801422119140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G034082P02AtanP6 : Rat := ((4199289688192497448841625304157282402792540724528946851559917601887962273635308770131376645044301395475864410400390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G034082P02AtanH6_exact : hsum (-q11EdgeS003G034082P02AtanDown ^ 2) 6 0 = q11EdgeS003G034082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge8 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (-40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082P02AtanH5_exact : hsum (-q11EdgeS003G034082P02AtanDown ^ 2) 5 1 = q11EdgeS003G034082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge8 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (-40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-40166375061062300625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH6)) = q11EdgeS003G034082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P02AtanDown ^ 2) 5 0 q11EdgeS003G034082P02AtanH6 q11EdgeS003G034082P02AtanH5 q11EdgeS003G034082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a2198b458042d344 : q11EdgeS003G034082P02AtanH4 = N3.frac (3324184506564680669736359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanH4_exact : hsum (-q11EdgeS003G034082P02AtanDown ^ 2) 4 2 = q11EdgeS003G034082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge8 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (-40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P02AtanH4 = N3.frac (3324184506564680669736359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a2198b458042d344
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-40166375061062300625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-40166375061062300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH5) = N3.frac (-40166375061062300625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-40166375061062300625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324184506564680669736359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH5)) = N3.frac (3324184506564680669736359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324184506564680669736359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324184506564680669736359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH5)) = q11EdgeS003G034082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P02AtanDown ^ 2) 4 1 q11EdgeS003G034082P02AtanH5 q11EdgeS003G034082P02AtanH4 q11EdgeS003G034082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_183f3b7a43ede5ea : q11EdgeS003G034082P02AtanH3 = N3.frac (1004678526432591317936759887942829203763536237671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanH3_exact : hsum (-q11EdgeS003G034082P02AtanDown ^ 2) 3 3 = q11EdgeS003G034082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge8 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (-40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P02AtanH3 = N3.frac (1004678526432591317936759887942829203763536237671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_183f3b7a43ede5ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P02AtanH4 = N3.frac (3324184506564680669736359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a2198b458042d344
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-40166375061062300625 : Int) * (3324184506564680669736359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-14835604629205475467633507087910321416769375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH4) = N3.frac (-14835604629205475467633507087910321416769375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-14835604629205475467633507087910321416769375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004678526432591317936759887942829203763536237671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH4)) = N3.frac (1004678526432591317936759887942829203763536237671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004678526432591317936759887942829203763536237671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004678526432591317936759887942829203763536237671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH4)) = q11EdgeS003G034082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P02AtanDown ^ 2) 3 2 q11EdgeS003G034082P02AtanH4 q11EdgeS003G034082P02AtanH3 q11EdgeS003G034082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_659bb960d5bddd76 : q11EdgeS003G034082P02AtanH2 = N3.frac (2125536103338951212243352300462335394138064943640970954271143720670961293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanH2_exact : hsum (-q11EdgeS003G034082P02AtanDown ^ 2) 2 4 = q11EdgeS003G034082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge8 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (-40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P02AtanH2 = N3.frac (2125536103338951212243352300462335394138064943640970954271143720670961293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_659bb960d5bddd76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P02AtanH3 = N3.frac (1004678526432591317936759887942829203763536237671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_183f3b7a43ede5ea
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-40166375061062300625 : Int) * (1004678526432591317936759887942829203763536237671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-40354294508486857310501023797689043375323957501620943782748051844375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH3) = N3.frac (-40354294508486857310501023797689043375323957501620943782748051844375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-40354294508486857310501023797689043375323957501620943782748051844375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125536103338951212243352300462335394138064943640970954271143720670961293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH3)) = N3.frac (2125536103338951212243352300462335394138064943640970954271143720670961293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125536103338951212243352300462335394138064943640970954271143720670961293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125536103338951212243352300462335394138064943640970954271143720670961293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH3)) = q11EdgeS003G034082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P02AtanDown ^ 2) 2 3 q11EdgeS003G034082P02AtanH3 q11EdgeS003G034082P02AtanH2 q11EdgeS003G034082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6c412a608a295b6d : q11EdgeS003G034082P02AtanH1 = N3.frac (642413625599886711005760195447839580212957516353910721867198963846273049221834701952485522386517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanH1_exact : hsum (-q11EdgeS003G034082P02AtanDown ^ 2) 1 5 = q11EdgeS003G034082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge8 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (-40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P02AtanH1 = N3.frac (642413625599886711005760195447839580212957516353910721867198963846273049221834701952485522386517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c412a608a295b6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P02AtanH2 = N3.frac (2125536103338951212243352300462335394138064943640970954271143720670961293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_659bb960d5bddd76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-40166375061062300625 : Int) * (2125536103338951212243352300462335394138064943640970954271143720670961293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-17075016066508238205809036990338919129067753725414697811548252167992557707862828036180941625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH2) = N3.frac (-17075016066508238205809036990338919129067753725414697811548252167992557707862828036180941625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-17075016066508238205809036990338919129067753725414697811548252167992557707862828036180941625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642413625599886711005760195447839580212957516353910721867198963846273049221834701952485522386517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH2)) = N3.frac (642413625599886711005760195447839580212957516353910721867198963846273049221834701952485522386517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642413625599886711005760195447839580212957516353910721867198963846273049221834701952485522386517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642413625599886711005760195447839580212957516353910721867198963846273049221834701952485522386517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH2)) = q11EdgeS003G034082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P02AtanDown ^ 2) 1 4 q11EdgeS003G034082P02AtanH2 q11EdgeS003G034082P02AtanH1 q11EdgeS003G034082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c34584dca3713944 : q11EdgeS003G034082P02AtanH0 = N3.frac (194164485393621932923603192790346459683873031468715495438264191741398074719903418125701485484553221717161795846731764873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanH0_exact : hsum (-q11EdgeS003G034082P02AtanDown ^ 2) 0 6 = q11EdgeS003G034082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge8 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (-40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P02AtanH0 = N3.frac (194164485393621932923603192790346459683873031468715495438264191741398074719903418125701485484553221717161795846731764873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c34584dca3713944
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P02AtanH1 = N3.frac (642413625599886711005760195447839580212957516353910721867198963846273049221834701952485522386517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6c412a608a295b6d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-40166375061062300625 : Int) * (642413625599886711005760195447839580212957516353910721867198963846273049221834701952485522386517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-8601142210060634507916823161269147559923656138225741384998154724842170034835767348018619519642560733266889500224375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH1) = N3.frac (-8601142210060634507916823161269147559923656138225741384998154724842170034835767348018619519642560733266889500224375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-8601142210060634507916823161269147559923656138225741384998154724842170034835767348018619519642560733266889500224375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194164485393621932923603192790346459683873031468715495438264191741398074719903418125701485484553221717161795846731764873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH1)) = N3.frac (194164485393621932923603192790346459683873031468715495438264191741398074719903418125701485484553221717161795846731764873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194164485393621932923603192790346459683873031468715495438264191741398074719903418125701485484553221717161795846731764873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194164485393621932923603192790346459683873031468715495438264191741398074719903418125701485484553221717161795846731764873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P02AtanDown ^ 2)) * q11EdgeS003G034082P02AtanH1)) = q11EdgeS003G034082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P02AtanDown ^ 2) 0 5 q11EdgeS003G034082P02AtanH1 q11EdgeS003G034082P02AtanH0 q11EdgeS003G034082P02AtanH1_exact hBridge33
theorem q11EdgeS003G034082P02AtanP0_exact : (q11EdgeS003G034082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G034082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_becf471b91038d9b : q11EdgeS003G034082P02AtanP1 = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanP1_exact : (q11EdgeS003G034082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G034082P02AtanP1 = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_becf471b91038d9b
  have hBridge2 : q11EdgeS003G034082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge10 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (40166375061062300625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P02AtanP0 * (q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40166375061062300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (40166375061062300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P02AtanP0 * (q11EdgeS003G034082P02AtanDown ^ 2)) = q11EdgeS003G034082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02AtanDown ^ 2) 0 q11EdgeS003G034082P02AtanP0 q11EdgeS003G034082P02AtanP1 q11EdgeS003G034082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e5b17bd148f4262a : q11EdgeS003G034082P02AtanP2 = N3.frac (1613337685545927534261573307617875390625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanP2_exact : (q11EdgeS003G034082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G034082P02AtanP2 = N3.frac (1613337685545927534261573307617875390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e5b17bd148f4262a
  have hBridge2 : q11EdgeS003G034082P02AtanP1 = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_becf471b91038d9b
  have hBridge3 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge10 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40166375061062300625 : Int) * (40166375061062300625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1613337685545927534261573307617875390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P02AtanP1 * (q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (1613337685545927534261573307617875390625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1613337685545927534261573307617875390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1613337685545927534261573307617875390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P02AtanP1 * (q11EdgeS003G034082P02AtanDown ^ 2)) = q11EdgeS003G034082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02AtanDown ^ 2) 1 q11EdgeS003G034082P02AtanP1 q11EdgeS003G034082P02AtanP2 q11EdgeS003G034082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb4c9503a08bdfd4 : q11EdgeS003G034082P02AtanP3 = N3.frac (64801926577783915828422845905315116338353544101133056640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanP3_exact : (q11EdgeS003G034082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G034082P02AtanP3 = N3.frac (64801926577783915828422845905315116338353544101133056640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bb4c9503a08bdfd4
  have hBridge2 : q11EdgeS003G034082P02AtanP2 = N3.frac (1613337685545927534261573307617875390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e5b17bd148f4262a
  have hBridge3 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge10 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1613337685545927534261573307617875390625 : Int) * (40166375061062300625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (64801926577783915828422845905315116338353544101133056640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P02AtanP2 * (q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (64801926577783915828422845905315116338353544101133056640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64801926577783915828422845905315116338353544101133056640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (64801926577783915828422845905315116338353544101133056640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P02AtanP2 * (q11EdgeS003G034082P02AtanDown ^ 2)) = q11EdgeS003G034082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02AtanDown ^ 2) 2 q11EdgeS003G034082P02AtanP2 q11EdgeS003G034082P02AtanP3 q11EdgeS003G034082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b9ca2d1e21d8b1e9 : q11EdgeS003G034082P02AtanP4 = N3.frac (2602858487602690153904686601804953192303337254154541605361166092089996337890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanP4_exact : (q11EdgeS003G034082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G034082P02AtanP4 = N3.frac (2602858487602690153904686601804953192303337254154541605361166092089996337890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b9ca2d1e21d8b1e9
  have hBridge2 : q11EdgeS003G034082P02AtanP3 = N3.frac (64801926577783915828422845905315116338353544101133056640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bb4c9503a08bdfd4
  have hBridge3 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge10 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64801926577783915828422845905315116338353544101133056640625 : Int) * (40166375061062300625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2602858487602690153904686601804953192303337254154541605361166092089996337890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P02AtanP3 * (q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (2602858487602690153904686601804953192303337254154541605361166092089996337890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2602858487602690153904686601804953192303337254154541605361166092089996337890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2602858487602690153904686601804953192303337254154541605361166092089996337890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P02AtanP3 * (q11EdgeS003G034082P02AtanDown ^ 2)) = q11EdgeS003G034082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02AtanDown ^ 2) 3 q11EdgeS003G034082P02AtanP3 q11EdgeS003G034082P02AtanP4 q11EdgeS003G034082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1680805ae99f718 : q11EdgeS003G034082P02AtanP5 = N3.frac (104547390243919031184871658042028917655326677344321441677985257407804962272097343673801422119140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanP5_exact : (q11EdgeS003G034082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G034082P02AtanP5 = N3.frac (104547390243919031184871658042028917655326677344321441677985257407804962272097343673801422119140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1680805ae99f718
  have hBridge2 : q11EdgeS003G034082P02AtanP4 = N3.frac (2602858487602690153904686601804953192303337254154541605361166092089996337890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b9ca2d1e21d8b1e9
  have hBridge3 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge10 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2602858487602690153904686601804953192303337254154541605361166092089996337890625 : Int) * (40166375061062300625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (104547390243919031184871658042028917655326677344321441677985257407804962272097343673801422119140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P02AtanP4 * (q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (104547390243919031184871658042028917655326677344321441677985257407804962272097343673801422119140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104547390243919031184871658042028917655326677344321441677985257407804962272097343673801422119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (104547390243919031184871658042028917655326677344321441677985257407804962272097343673801422119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P02AtanP4 * (q11EdgeS003G034082P02AtanDown ^ 2)) = q11EdgeS003G034082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02AtanDown ^ 2) 4 q11EdgeS003G034082P02AtanP4 q11EdgeS003G034082P02AtanP5 q11EdgeS003G034082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_07396e40f3c37085 : q11EdgeS003G034082P02AtanP6 = N3.frac (4199289688192497448841625304157282402792540724528946851559917601887962273635308770131376645044301395475864410400390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanP6_exact : (q11EdgeS003G034082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G034082P02AtanP6 = N3.frac (4199289688192497448841625304157282402792540724528946851559917601887962273635308770131376645044301395475864410400390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_07396e40f3c37085
  have hBridge2 : q11EdgeS003G034082P02AtanP5 = N3.frac (104547390243919031184871658042028917655326677344321441677985257407804962272097343673801422119140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1680805ae99f718
  have hBridge3 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6337694775 : Int) * (6337694775 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (40166375061062300625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P02AtanDown ^ 2) = (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanDown) := pow_two q11EdgeS003G034082P02AtanDown
  have hBridge10 : (q11EdgeS003G034082P02AtanDown ^ 2) = N3.frac (40166375061062300625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104547390243919031184871658042028917655326677344321441677985257407804962272097343673801422119140625 : Int) * (40166375061062300625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4199289688192497448841625304157282402792540724528946851559917601887962273635308770131376645044301395475864410400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P02AtanP5 * (q11EdgeS003G034082P02AtanDown ^ 2)) = N3.frac (4199289688192497448841625304157282402792540724528946851559917601887962273635308770131376645044301395475864410400390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4199289688192497448841625304157282402792540724528946851559917601887962273635308770131376645044301395475864410400390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4199289688192497448841625304157282402792540724528946851559917601887962273635308770131376645044301395475864410400390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P02AtanP5 * (q11EdgeS003G034082P02AtanDown ^ 2)) = q11EdgeS003G034082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P02AtanDown ^ 2) 5 q11EdgeS003G034082P02AtanP5 q11EdgeS003G034082P02AtanP6 q11EdgeS003G034082P02AtanP5_exact hBridge19
def q11EdgeS003G034082P02AtanSeries : QI := ⟨((4834862524773225986952344000828209777396658570091307237012672633557784862462058327702192461899495946673837916562489766127626615365782094149050001913805525 : Rat) / (1001 * 2 ^ 507)), ((4834862525154679880856926739933678579488657139077184231117164483528372516504028154934195306538532942729015994383952883678444638763650410420675377108092203 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS003G034082P02AtanShifted : QI := ⟨((51299141195326859555142126373844249898124884823756225917793146803216243420636804580950252981383734645864682813446496722397797670333045875662985730969299531484436323587033 : Rat) / (477313995361328125 * 2 ^ 507)), ((51299141195508750946297087350789412925475357516215394467547728099241233151822622366239466975777328090112570109455813173110800657968496405633232690888136642615281276726311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G034082P02AtanPositive : QI := ⟨((262847085183349985625601901199902297916123937377609564271164597295081373648642623573004862827009772488862538750107081445083497511786984489102875327485004418358635277800409 : Rat) / (477313995361328125 * 2 ^ 507)), ((262847085183531877017756820672484679575030563294716079851976569548164806938871646515601275896782113256547362497049695643998416261999243988518992182973431153038791100116007 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G034082P02AtanValue : QI := ⟨((1445077109435 : Rat) / 1099511627776), ((1445077109437 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8ab941e963fd25e7 : q11EdgeS003G034082P02AtanSeries.lo = N3.frac (4834862524773225986952344000828209777396658570091307237012672633557784862462058327702192461899495946673837916562489766127626615365782094149050001913805525) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a751708d3c0b412d : q11EdgeS003G034082P02AtanSeries.hi = N3.frac (4834862525154679880856926739933678579488657139077184231117164483528372516504028154934195306538532942729015994383952883678444638763650410420675377108092203) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanSeries_exact : atser q11EdgeS003G034082P02AtanRatio = q11EdgeS003G034082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082P02AtanRatio q11EdgeS003G034082P02AtanDown q11EdgeS003G034082P02AtanUp q11EdgeS003G034082P02AtanH0 q11EdgeS003G034082P02AtanP6 q11EdgeS003G034082P02AtanSeries
    q11EdgeS003G034082P02AtanDown_exact q11EdgeS003G034082P02AtanUp_exact q11EdgeS003G034082P02AtanH0_exact q11EdgeS003G034082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P02AtanDown = N3.frac (6337694775) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G034082P02AtanUp = N3.frac (12675389551) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P02AtanH0 = N3.frac (194164485393621932923603192790346459683873031468715495438264191741398074719903418125701485484553221717161795846731764873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c34584dca3713944
  have hBridge7 : q11EdgeS003G034082P02AtanP6 = N3.frac (4199289688192497448841625304157282402792540724528946851559917601887962273635308770131376645044301395475864410400390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_07396e40f3c37085
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6337694775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6337694775 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G034082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (6337694775 : Int) * (194164485393621932923603192790346459683873031468715495438264191741398074719903418125701485484553221717161795846731764873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (1230555244569721542615320429120696427978230263302688771400623303069056729347391481559898597765191296486272841367448607062140638575 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanH0) = N3.frac (1230555244569721542615320429120696427978230263302688771400623303069056729347391481559898597765191296486272841367448607062140638575) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6337694775 : Int) * (4199289688192497448841625304157282402792540724528946851559917601887962273635308770131376645044301395475864410400390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (26613816315568970275724398492665394462377730758821820797383990384915868637015616647973301826854298597632594512403011322021484375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanP6) = N3.frac (26613816315568970275724398492665394462377730758821820797383990384915868637015616647973301826854298597632594512403011322021484375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (26613816315568970275724398492665394462377730758821820797383990384915868637015616647973301826854298597632594512403011322021484375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (26613816315568970275724398492665394462377730758821820797383990384915868637015616647973301826854298597632594512403011322021484375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanP6) / (13 : Rat)) = N3.frac (26613816315568970275724398492665394462377730758821820797383990384915868637015616647973301826854298597632594512403011322021484375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((1230555244569721542615320429120696427978230263302688771400623303069056729347391481559898597765191296486272841367448607062140638575 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (26613816315568970275724398492665394462377730758821820797383990384915868637015616647973301826854298597632594512403011322021484375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (4834862524773225986952344000828209777396658570091307237012672633557784862462058327702192461899495946673837916562489766127626615365782094149050001913805525 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanH0) - ((q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanP6) / (13 : Rat))) = N3.frac (4834862524773225986952344000828209777396658570091307237012672633557784862462058327702192461899495946673837916562489766127626615365782094149050001913805525) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((1230555244569721542615320429120696427978230263302688771400623303069056729347391481559898597765191296486272841367448607062140638575 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (26613816315568970275724398492665394462377730758821820797383990384915868637015616647973301826854298597632594512403011322021484375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (4834862524773225986952348099355922375018081031648675107483419839728321721022461124836711738943266047078801704450971101689610650785337004212793593222399275 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanH0) + ((q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanP6) / (13 : Rat))) = N3.frac (4834862524773225986952348099355922375018081031648675107483419839728321721022461124836711738943266047078801704450971101689610650785337004212793593222399275) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12675389551 : Int) * 549755813888 - (6337694775 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G034082P02AtanUp - q11EdgeS003G034082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((4834862524773225986952348099355922375018081031648675107483419839728321721022461124836711738943266047078801704450971101689610650785337004212793593222399275 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (4834862525154679880856926739933678579488657139077184231117164483528372516504028154934195306538532942729015994383952883678444638763650410420675377108092203 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanH0) + ((q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P02AtanUp - q11EdgeS003G034082P02AtanDown)) = N3.frac (4834862525154679880856926739933678579488657139077184231117164483528372516504028154934195306538532942729015994383952883678444638763650410420675377108092203) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G034082P02AtanSeries.lo = N3.frac (4834862524773225986952344000828209777396658570091307237012672633557784862462058327702192461899495946673837916562489766127626615365782094149050001913805525) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ab941e963fd25e7
  have hBridge52 : q11EdgeS003G034082P02AtanSeries.hi = N3.frac (4834862525154679880856926739933678579488657139077184231117164483528372516504028154934195306538532942729015994383952883678444638763650410420675377108092203) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a751708d3c0b412d
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (4834862524773225986952344000828209777396658570091307237012672633557784862462058327702192461899495946673837916562489766127626615365782094149050001913805525 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (4834862524773225986952344000828209777396658570091307237012672633557784862462058327702192461899495946673837916562489766127626615365782094149050001913805525 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanH0) - ((q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanP6) / (13 : Rat))) = q11EdgeS003G034082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (4834862525154679880856926739933678579488657139077184231117164483528372516504028154934195306538532942729015994383952883678444638763650410420675377108092203 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (4834862525154679880856926739933678579488657139077184231117164483528372516504028154934195306538532942729015994383952883678444638763650410420675377108092203 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanH0) + ((q11EdgeS003G034082P02AtanDown * q11EdgeS003G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P02AtanUp - q11EdgeS003G034082P02AtanDown)) = q11EdgeS003G034082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_75f233daba757ea7 : q11EdgeS003G034082P02AtanShifted.lo = N3.frac (51299141195326859555142126373844249898124884823756225917793146803216243420636804580950252981383734645864682813446496722397797670333045875662985730969299531484436323587033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2665804f3609ab6d : q11EdgeS003G034082P02AtanShifted.hi = N3.frac (51299141195508750946297087350789412925475357516215394467547728099241233151822622366239466975777328090112570109455813173110800657968496405633232690888136642615281276726311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanShifted_exact : atanS q11EdgeS003G034082P02AtanReduced = q11EdgeS003G034082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082P02AtanReduced q11EdgeS003G034082P02AtanRatio q11EdgeS003G034082P02AtanIndex q11EdgeS003G034082P02AtanSeries q11EdgeS003G034082P02AtanShifted
    q11EdgeS003G034082P02AtanIndex_exact q11EdgeS003G034082P02AtanRatio_exact q11EdgeS003G034082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082P02AtanSeries.lo = N3.frac (4834862524773225986952344000828209777396658570091307237012672633557784862462058327702192461899495946673837916562489766127626615365782094149050001913805525) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ab941e963fd25e7
  have hBridge9 : q11EdgeS003G034082P02AtanSeries.hi = N3.frac (4834862525154679880856926739933678579488657139077184231117164483528372516504028154934195306538532942729015994383952883678444638763650410420675377108092203) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a751708d3c0b412d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (4834862524773225986952344000828209777396658570091307237012672633557784862462058327702192461899495946673837916562489766127626615365782094149050001913805525 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (51299141195326859555142126373844249898124884823756225917793146803216243420636804580950252981383734645864682813446496722397797670333045875662985730969299531484436323587033 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G034082P02AtanSeries.lo) = N3.frac (51299141195326859555142126373844249898124884823756225917793146803216243420636804580950252981383734645864682813446496722397797670333045875662985730969299531484436323587033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (4834862525154679880856926739933678579488657139077184231117164483528372516504028154934195306538532942729015994383952883678444638763650410420675377108092203 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (51299141195508750946297087350789412925475357516215394467547728099241233151822622366239466975777328090112570109455813173110800657968496405633232690888136642615281276726311 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G034082P02AtanSeries.hi) = N3.frac (51299141195508750946297087350789412925475357516215394467547728099241233151822622366239466975777328090112570109455813173110800657968496405633232690888136642615281276726311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082P02AtanShifted.lo = N3.frac (51299141195326859555142126373844249898124884823756225917793146803216243420636804580950252981383734645864682813446496722397797670333045875662985730969299531484436323587033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_75f233daba757ea7
  have hBridge21 : q11EdgeS003G034082P02AtanShifted.hi = N3.frac (51299141195508750946297087350789412925475357516215394467547728099241233151822622366239466975777328090112570109455813173110800657968496405633232690888136642615281276726311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2665804f3609ab6d
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (51299141195326859555142126373844249898124884823756225917793146803216243420636804580950252981383734645864682813446496722397797670333045875662985730969299531484436323587033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (51299141195326859555142126373844249898124884823756225917793146803216243420636804580950252981383734645864682813446496722397797670333045875662985730969299531484436323587033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G034082P02AtanSeries.lo) = q11EdgeS003G034082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (51299141195508750946297087350789412925475357516215394467547728099241233151822622366239466975777328090112570109455813173110800657968496405633232690888136642615281276726311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (51299141195508750946297087350789412925475357516215394467547728099241233151822622366239466975777328090112570109455813173110800657968496405633232690888136642615281276726311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G034082P02AtanSeries.hi) = q11EdgeS003G034082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d121aa466ce08d3d : q11EdgeS003G034082P02AtanPositive.lo = N3.frac (262847085183349985625601901199902297916123937377609564271164597295081373648642623573004862827009772488862538750107081445083497511786984489102875327485004418358635277800409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e9dbce82b251443 : q11EdgeS003G034082P02AtanPositive.hi = N3.frac (262847085183531877017756820672484679575030563294716079851976569548164806938871646515601275896782113256547362497049695643998416261999243988518992182973431153038791100116007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P02AtanPositive_exact : atanP q11EdgeS003G034082P02AtanMagnitude = q11EdgeS003G034082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082P02AtanMagnitude q11EdgeS003G034082P02AtanReduced q11EdgeS003G034082P02AtanShifted q11EdgeS003G034082P02AtanPositive
    q11EdgeS003G034082P02AtanReduced_exact q11EdgeS003G034082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P02AtanMagnitude = N3.frac (2345462365245536347829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (1 : Int) * 615177522025000000000 < (2345462365245536347829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1730284843220536347828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082P02AtanShifted.lo = N3.frac (51299141195326859555142126373844249898124884823756225917793146803216243420636804580950252981383734645864682813446496722397797670333045875662985730969299531484436323587033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_75f233daba757ea7
  have hBridge24 : q11EdgeS003G034082P02AtanShifted.hi = N3.frac (51299141195508750946297087350789412925475357516215394467547728099241233151822622366239466975777328090112570109455813173110800657968496405633232690888136642615281276726311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2665804f3609ab6d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (51299141195508750946297087350789412925475357516215394467547728099241233151822622366239466975777328090112570109455813173110800657968496405633232690888136642615281276726311 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (262847085183349985625601901199902297916123937377609564271164597295081373648642623573004862827009772488862538750107081445083497511786984489102875327485004418358635277800409 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P02AtanShifted.hi) = N3.frac (262847085183349985625601901199902297916123937377609564271164597295081373648642623573004862827009772488862538750107081445083497511786984489102875327485004418358635277800409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (51299141195326859555142126373844249898124884823756225917793146803216243420636804580950252981383734645864682813446496722397797670333045875662985730969299531484436323587033 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (262847085183531877017756820672484679575030563294716079851976569548164806938871646515601275896782113256547362497049695643998416261999243988518992182973431153038791100116007 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P02AtanShifted.lo) = N3.frac (262847085183531877017756820672484679575030563294716079851976569548164806938871646515601275896782113256547362497049695643998416261999243988518992182973431153038791100116007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082P02AtanPositive.lo = N3.frac (262847085183349985625601901199902297916123937377609564271164597295081373648642623573004862827009772488862538750107081445083497511786984489102875327485004418358635277800409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d121aa466ce08d3d
  have hBridge46 : q11EdgeS003G034082P02AtanPositive.hi = N3.frac (262847085183531877017756820672484679575030563294716079851976569548164806938871646515601275896782113256547362497049695643998416261999243988518992182973431153038791100116007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e9dbce82b251443
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (262847085183349985625601901199902297916123937377609564271164597295081373648642623573004862827009772488862538750107081445083497511786984489102875327485004418358635277800409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (262847085183349985625601901199902297916123937377609564271164597295081373648642623573004862827009772488862538750107081445083497511786984489102875327485004418358635277800409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P02AtanShifted.hi) = q11EdgeS003G034082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (262847085183531877017756820672484679575030563294716079851976569548164806938871646515601275896782113256547362497049695643998416261999243988518992182973431153038791100116007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (262847085183531877017756820672484679575030563294716079851976569548164806938871646515601275896782113256547362497049695643998416261999243988518992182973431153038791100116007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P02AtanShifted.lo) = q11EdgeS003G034082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082P02AtanValue_exact : atanI q11EdgeS003G034082P02AtanArgument = q11EdgeS003G034082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082P02AtanArgument q11EdgeS003G034082P02AtanMagnitude q11EdgeS003G034082P02AtanPositive q11EdgeS003G034082P02AtanValue
    q11EdgeS003G034082P02AtanMagnitude_exact q11EdgeS003G034082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P02AtanArgument = N3.frac (2345462365245536347829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (2345462365245536347829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2345462365245536347829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P02AtanPositive.lo = N3.frac (262847085183349985625601901199902297916123937377609564271164597295081373648642623573004862827009772488862538750107081445083497511786984489102875327485004418358635277800409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d121aa466ce08d3d
  have hBridge10 : q11EdgeS003G034082P02AtanPositive.hi = N3.frac (262847085183531877017756820672484679575030563294716079851976569548164806938871646515601275896782113256547362497049695643998416261999243988518992182973431153038791100116007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e9dbce82b251443
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1445077109435 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (262847085183349985625601901199902297916123937377609564271164597295081373648642623573004862827009772488862538750107081445083497511786984489102875327485004418358635277800409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41482409453312535796414177571583938869015055124544831304106105912151340951574693193584455124893029066343067384582223662575844622374982136237290144215172440225656428560384 rfl
  have hInt13 : (262847085183349985625601901199902297916123937377609564271164597295081373648642623573004862827009772488862538750107081445083497511786984489102875327485004418358635277800409 : Int) * 1099511627776 < ((1445077109435 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 158509289674131190514816467357885467342463136287143880504534925549288474124174771493802835061766520574040085130779570226598134491542942573624883691048827559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G034082P02AtanPositive.lo) = N3.frac (1445077109435) 1099511627776 := root129_rdn_cert (1445077109435 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1445077109437 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (262847085183531877017756820672484679575030563294716079851976569548164806938871646515601275896782113256547362497049695643998416261999243988518992182973431153038791100116007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41482410992567075150437392685426003167230653946933803272177046529131977328056770670464624157139496358493155978932997750066853222390622773485754886445771359772639003410431 rfl
  have hInt17 : (262847085183531877017756820672484679575030563294716079851976569548164806938871646515601275896782113256547362497049695643998416261999243988518992182973431153038791100116007 : Int) * 1099511627776 ≤ (1445077109437 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 158509288134876651160793252244043403044247537464754908536463984932307837747692694016922666029520053281889996536428796139107125891527301936376418948818228640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G034082P02AtanPositive.hi) = N3.frac (1445077109437) 1099511627776 := root129_rup_cert (1445077109437 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082P02AtanValue.lo = N3.frac (1445077109435) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G034082P02AtanValue.hi = N3.frac (1445077109437) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1445077109435 : Int) * 1099511627776 = (1445077109435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082P02AtanPositive.lo) = q11EdgeS003G034082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1445077109437 : Int) * 1099511627776 = (1445077109437 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082P02AtanPositive.hi) = q11EdgeS003G034082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082P02 : EV := ⟨⟨((-18650185493 : Rat) / 274877906944), ((-4662546373 : Rat) / 68719476736)⟩, ⟨((1357793159073 : Rat) / 2199023255552), ((1357793159075 : Rat) / 2199023255552)⟩, ⟨((1445077109435 : Rat) / 1099511627776), ((1445077109437 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G034082P02AtU_exact : edge q11EdgeS003G034082P02U q11EdgeS003G034082Y = q11EdgeS003G034082P02 := by
  refine q11Edge082_exact q11EdgeS003G034082P02U q11EdgeS003G034082Y q11EdgeS003G034082P02LogArgument q11EdgeS003G034082P02AtanArgument q11EdgeS003G034082P02LogValue q11EdgeS003G034082P02AtanValue q11EdgeS003G034082P02
    q11EdgeS003G034082P02LogArgument_exact q11EdgeS003G034082P02AtanArgument_exact q11EdgeS003G034082P02LogValue_exact q11EdgeS003G034082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P02U = N3.frac (2345462365245536347829) (1307732443485794605000) := rfl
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
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (2345462365245536347829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2345462365245536347829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082P02LogValue.lo = N3.frac (1357793159073) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G034082P02LogValue.hi = N3.frac (1357793159075) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1357793159073 : Int) * (2199023255552 : Int) = (1357793159073 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.lo) = N3.frac (1357793159073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1357793159075 : Int) * (2199023255552 : Int) = (1357793159075 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.hi) = N3.frac (1357793159075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082P02AtanValue.lo = N3.frac (1445077109435) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G034082P02AtanValue.hi = N3.frac (1445077109437) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1357793159073 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-841230096479 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.lo) - (1 : Rat)) = N3.frac (-841230096479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2345462365245536347829 : Int) * (-841230096479 : Int) * (2875734055265103907352697896960000 : Int) = (-1973073531803366078408290972194091 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1973073531803366078408290972194091) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (1445077109435 : Int) * (4493334461351724855238590464 : Int) = (2778059235366478274393359375 : Int) * 261546488697158921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082P02AtanValue.lo) = N3.frac (2778059235366478274393359375) (4493334461351724855238590464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1973073531803366078408290972194091 : Int) * 4493334461351724855238590464 + (2778059235366478274393359375 : Int) * 2875734055265103907352697896960000) * (2875734055265103907352697896960000 : Int) = (-195115621168819982796540972194091 : Int) * 2875734055265103907352697896960000 * 4493334461351724855238590464 := rfl
  have hBridge57 : ((q11EdgeS003G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P02AtanValue.lo)) = N3.frac (-195115621168819982796540972194091) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1357793159075 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-841230096477 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.hi) - (1 : Rat)) = N3.frac (-841230096477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2345462365245536347829 : Int) * (-841230096477 : Int) * (2875734055265103907352697896960000 : Int) = (-1973073531798675153677799899498433 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1973073531798675153677799899498433) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (1445077109437 : Int) * (4493334461351724855238590464 : Int) = (2778059235370323133906015625 : Int) * 261546488697158921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082P02AtanValue.hi) = N3.frac (2778059235370323133906015625) (4493334461351724855238590464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1973073531798675153677799899498433 : Int) * 4493334461351724855238590464 + (2778059235370323133906015625 : Int) * 2875734055265103907352697896960000) * (2875734055265103907352697896960000 : Int) = (-195115621161668347977949899498433 : Int) * 2875734055265103907352697896960000 * 4493334461351724855238590464 := rfl
  have hBridge77 : ((q11EdgeS003G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P02AtanValue.hi)) = N3.frac (-195115621161668347977949899498433) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2875734055265103907352697896960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-74600741972 : Int) * 2875734055265103907352697896960000 ≤ (-195115621168819982796540972194091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1070581666446528449777453586448384 rfl
  have hInt80 : (-195115621168819982796540972194091 : Int) * 1099511627776 < ((-74600741972 : Int)+1) * 2875734055265103907352697896960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1805152388818575457575244310511615 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P02AtanValue.lo))) = N3.frac (-74600741972) 1099511627776 := root129_rdn_cert (-74600741972 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2875734055265103907352697896960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-74600741968 : Int)-1) * 2875734055265103907352697896960000 < (-195115621161668347977949899498433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306685141299805534224235722964991 rfl
  have hInt84 : (-195115621161668347977949899498433 : Int) * 1099511627776 ≤ (-74600741968 : Int) * 2875734055265103907352697896960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2569048913965298373128462173995008 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P02AtanValue.hi))) = N3.frac (-74600741968) 1099511627776 := root129_rup_cert (-74600741968 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082P02.g.lo = N3.frac (-18650185493) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-74600741972 : Int) * 274877906944 = (-18650185493 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P02AtanValue.lo))) = q11EdgeS003G034082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082P02.g.hi = N3.frac (-4662546373) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-74600741968 : Int) * 68719476736 = (-4662546373 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P02AtanValue.hi))) = q11EdgeS003G034082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082P02.l.lo = N3.frac (1357793159073) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1357793159073 : Int) * 2199023255552 = (1357793159073 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.lo) = q11EdgeS003G034082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082P02.l.hi = N3.frac (1357793159075) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1357793159075 : Int) * 2199023255552 = (1357793159075 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P02LogValue.hi) = q11EdgeS003G034082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082P02.a.lo = N3.frac (1445077109435) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1445077109435 : Int) * 1099511627776 = (1445077109435 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G034082P02AtanValue.lo = q11EdgeS003G034082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082P02.a.hi = N3.frac (1445077109437) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1445077109437 : Int) * 1099511627776 = (1445077109437 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G034082P02AtanValue.hi = q11EdgeS003G034082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082P02_exact : edge (q11EdgeS003G034082X - pinnedEdge 2) q11EdgeS003G034082Y = q11EdgeS003G034082P02 := by
  rw [q11EdgeS003G034082P02U_exact]
  exact q11EdgeS003G034082P02AtU_exact

end Li2Lean.P0.Q11Data
end
