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
def q11EdgeS003G034082F02U : Rat := ((6268659695702920162829 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082F02LogArgument : Rat := ((39674537764135046972652700709621547873283241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082F02AtanArgument : Rat := ((6268659695702920162829 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082F02U_exact : q11EdgeS003G034082X + frequencyEdge 2 = q11EdgeS003G034082F02U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 2 + (5 : Int) * 1307732443485794605000) * (1307732443485794605000 : Int) = (6268659695702920162829 : Int) * 1307732443485794605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G034082X + frequencyEdge 2) = N3.frac (6268659695702920162829) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082F02U = N3.frac (6268659695702920162829) (1307732443485794605000) := rfl
  have hInt9 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6268659695702920162829 : Int) * 1307732443485794605000 = (6268659695702920162829 : Int) * 1307732443485794605000 := rfl
  have hBridge12 : (q11EdgeS003G034082X + frequencyEdge 2) = q11EdgeS003G034082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082F02LogArgument_exact : q11EdgeS003G034082F02U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082F02LogArgument := by
  have hBridge1 : q11EdgeS003G034082F02U = N3.frac (6268659695702920162829) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6268659695702920162829 : Int) * (6268659695702920162829 : Int) * (1710164143745326980421736428247106025000000 : Int) = (39296094380530227612552075709621547873283241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082F02U * q11EdgeS003G034082F02U) = N3.frac (39296094380530227612552075709621547873283241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02U ^ 2) = (q11EdgeS003G034082F02U * q11EdgeS003G034082F02U) := pow_two q11EdgeS003G034082F02U
  have hBridge8 : (q11EdgeS003G034082F02U ^ 2) = N3.frac (39296094380530227612552075709621547873283241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((39296094380530227612552075709621547873283241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (39674537764135046972652700709621547873283241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082F02U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (39674537764135046972652700709621547873283241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082F02LogArgument = N3.frac (39674537764135046972652700709621547873283241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39674537764135046972652700709621547873283241 : Int) * 1710164143745326980421736428247106025000000 = (39674537764135046972652700709621547873283241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082F02U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082F02AtanArgument_exact : q11EdgeS003G034082F02U / q11EdgeS003G034082Y = q11EdgeS003G034082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G034082F02U = N3.frac (6268659695702920162829) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6268659695702920162829 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (6268659695702920162829 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082F02U / q11EdgeS003G034082Y) = N3.frac (6268659695702920162829) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082F02AtanArgument = N3.frac (6268659695702920162829) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6268659695702920162829 : Int) * 615177522025000000000 = (6268659695702920162829 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082F02U / q11EdgeS003G034082Y) = q11EdgeS003G034082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082F02LogK : Int := 5
def q11EdgeS003G034082F02LogDown : Rat := ((797120406501 : Rat) / 1099511627776)
def q11EdgeS003G034082F02LogUp : Rat := ((398560203251 : Rat) / 549755813888)
def q11EdgeS003G034082F02LogY : Rat := ((-302391221275 : Rat) / 1896632034277)
theorem q11EdgeS003G034082F02LogK_exact : logRed q11EdgeS003G034082F02LogArgument = q11EdgeS003G034082F02LogK := by
  have hBridge1 : q11EdgeS003G034082F02LogArgument = N3.frac (39674537764135046972652700709621547873283241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (785284974689432536503660461077636429750361 : Int) * 39674537764135046972652700709621547873283241 + (-18218028075183036886554376863653490318915723 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082F02LogArgument.num = (39674537764135046972652700709621547873283241 : Int) ∧ q11EdgeS003G034082F02LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (785284974689432536503660461077636429750361) (-18218028075183036886554376863653490318915723) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 39674537764135046972652700709621547873283241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (39674537764135046972652700709621547873283241 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 39674537764135046972652700709621547873283241 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1710164143745326980421736428247106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1710164143745326980421736428247106025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1710164143745326980421736428247106025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27362626299925231686747782851953696400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39674537764135046972652700709621547873283241 : Int) * 1 * (27362626299925231686747782851953696400000000 : Int) = (39674537764135046972652700709621547873283241 : Int) * 1710164143745326980421736428247106025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082F02LogArgument / pow2z (4 : Int)) = N3.frac (39674537764135046972652700709621547873283241) (27362626299925231686747782851953696400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (27362626299925231686747782851953696400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27362626299925231686747782851953696399999999 rfl
  have hInt41 : (4 : Int) * 27362626299925231686747782851953696400000000 < (39674537764135046972652700709621547873283241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9573108092704214170966970721049858019849722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G034082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G034082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 39674537764135046972652700709621547873283241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G034082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G034082F02LogDown_exact : rdn (q11EdgeS003G034082F02LogArgument / pow2z q11EdgeS003G034082F02LogK) = q11EdgeS003G034082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G034082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F02LogArgument = N3.frac (39674537764135046972652700709621547873283241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54725252599850463373495565703907392800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39674537764135046972652700709621547873283241 : Int) * 1 * (54725252599850463373495565703907392800000000 : Int) = (39674537764135046972652700709621547873283241 : Int) * 1710164143745326980421736428247106025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F02LogArgument / pow2z q11EdgeS003G034082F02LogK) = N3.frac (39674537764135046972652700709621547873283241) (54725252599850463373495565703907392800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54725252599850463373495565703907392800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (797120406501 : Int) * 54725252599850463373495565703907392800000000 ≤ (39674537764135046972652700709621547873283241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41800593497594790738923254283286700610902016 rfl
  have hInt18 : (39674537764135046972652700709621547873283241 : Int) * 1099511627776 < ((797120406501 : Int)+1) * 54725252599850463373495565703907392800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12924659102255672634572311420620692189097983 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082F02LogArgument / pow2z q11EdgeS003G034082F02LogK)) = N3.frac (797120406501) 1099511627776 := root129_rdn_cert (797120406501 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082F02LogDown = N3.frac (797120406501) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (797120406501 : Int) * 1099511627776 = (797120406501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082F02LogArgument / pow2z q11EdgeS003G034082F02LogK)) = q11EdgeS003G034082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082F02LogUp_exact : rup (q11EdgeS003G034082F02LogArgument / pow2z q11EdgeS003G034082F02LogK) = q11EdgeS003G034082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G034082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G034082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F02LogArgument = N3.frac (39674537764135046972652700709621547873283241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (54725252599850463373495565703907392800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39674537764135046972652700709621547873283241 : Int) * 1 * (54725252599850463373495565703907392800000000 : Int) = (39674537764135046972652700709621547873283241 : Int) * 1710164143745326980421736428247106025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F02LogArgument / pow2z q11EdgeS003G034082F02LogK) = N3.frac (39674537764135046972652700709621547873283241) (54725252599850463373495565703907392800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (54725252599850463373495565703907392800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((797120406502 : Int)-1) * 54725252599850463373495565703907392800000000 < (39674537764135046972652700709621547873283241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41800593497594790738923254283286700610902015 rfl
  have hInt18 : (39674537764135046972652700709621547873283241 : Int) * 1099511627776 ≤ (797120406502 : Int) * 54725252599850463373495565703907392800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12924659102255672634572311420620692189097984 rfl
  have hBridge19 : (rup (q11EdgeS003G034082F02LogArgument / pow2z q11EdgeS003G034082F02LogK)) = N3.frac (797120406502) 1099511627776 := root129_rup_cert (797120406502 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082F02LogUp = N3.frac (398560203251) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (797120406502 : Int) * 549755813888 = (398560203251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082F02LogArgument / pow2z q11EdgeS003G034082F02LogK)) = q11EdgeS003G034082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082F02LogY_exact : logCoordinate q11EdgeS003G034082F02LogDown = q11EdgeS003G034082F02LogY := by
  have hBridge1 : q11EdgeS003G034082F02LogDown = N3.frac (797120406501) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((797120406501 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-302391221275 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082F02LogDown - (1 : Rat)) = N3.frac (-302391221275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((797120406501 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1896632034277 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082F02LogDown + (1 : Rat)) = N3.frac (1896632034277) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-302391221275 : Int) * 1099511627776 * (1896632034277 : Int) = (-302391221275 : Int) * 1099511627776 * (1896632034277 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082F02LogDown - (1 : Rat)) / (q11EdgeS003G034082F02LogDown + (1 : Rat))) = N3.frac (-302391221275) (1896632034277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082F02LogDown = ((q11EdgeS003G034082F02LogDown - (1 : Rat)) / (q11EdgeS003G034082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082F02LogDown = N3.frac (-302391221275) (1896632034277) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt23 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-302391221275 : Int) * 1896632034277 = (-302391221275 : Int) * 1896632034277 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082F02LogDown = q11EdgeS003G034082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082F02LogH0 : Rat := ((38272993937718602190054521590025822052103542924964227025654534676626371579927039931544961799331230457037321494096990207581012 : Rat) / 37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887)
def q11EdgeS003G034082F02LogH1 : Rat := ((3570907383340388713216832483815146084505209672294464189609861962470193340503974311677351866675182101 : Rat) / 10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303)
def q11EdgeS003G034082F02LogH2 : Rat := ((2986827018919919684752586937725619114911521536198466118714469731287239494432 : Rat) / 14662534369482466312622505695522492335243867524728218548685700252141458894035)
def q11EdgeS003G034082F02LogH3 : Rat := ((118809880321247637797824435717159359030591873189469 : Rat) / 815216339433430643967828488479465577405841584328783)
def q11EdgeS003G034082F02LogH4 : Rat := ((3672027987658227131424604 : Rat) / 32374917661011401726214561)
def q11EdgeS003G034082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082F02LogP1 : Rat := ((91440450704186012625625 : Rat) / 3597213073445711302912729)
def q11EdgeS003G034082F02LogP2 : Rat := ((8361356024984672252263603440076891906406640625 : Rat) / 12939941895768740380441722039356596466759390227441)
def q11EdgeS003G034082F02LogP3 : Rat := ((764566163422759633226699494761779487562825488863956260981592041015625 : Rat) / 46547728157087194643246049827055531222996404840407043011700635721083996489)
def q11EdgeS003G034082F02LogP4 : Rat := ((69912274576547479113229435963645963819680424753798121646026684380458347581591919097900390625 : Rat) / 167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481)
def q11EdgeS003G034082F02LogP5 : Rat := ((6392809897034306804126125405112820144818691012511490988998167603358438883370275729790917600636339283084869384765625 : Rat) / 602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649)
def q11EdgeS003G034082F02LogP6 : Rat := ((584561418250997990473575591214078163180974709021850956467840003245574232701431020033530823225491762861113090666774888110220432281494140625 : Rat) / 2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121)
theorem q11EdgeS003G034082F02LogH6_exact : hsum (q11EdgeS003G034082F02LogY ^ 2) 6 0 = q11EdgeS003G034082F02LogH6 := by
  have hBridge1 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt2 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge6 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge8 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082F02LogH5_exact : hsum (q11EdgeS003G034082F02LogY ^ 2) 5 1 = q11EdgeS003G034082F02LogH5 := by
  have hBridge1 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt2 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge6 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge8 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91440450704186012625625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3597213073445711302912729 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH6)) = q11EdgeS003G034082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 5 0 q11EdgeS003G034082F02LogH6 q11EdgeS003G034082F02LogH5 q11EdgeS003G034082F02LogH6_exact hBridge32
theorem q11EdgeS003G034082F02LogH4_exact : hsum (q11EdgeS003G034082F02LogY ^ 2) 4 2 = q11EdgeS003G034082F02LogH4 := by
  have hBridge1 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt2 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge6 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge8 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F02LogH4 = N3.frac (3672027987658227131424604) (32374917661011401726214561) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91440450704186012625625 : Int) * (1 : Int) * (3597213073445711302912729 : Int) = (8312768245835092056875 : Int) * 3597213073445711302912729 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH5) = N3.frac (8312768245835092056875) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32374917661011401726214561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3597213073445711302912729 + (8312768245835092056875 : Int) * 9) * (32374917661011401726214561 : Int) = (3672027987658227131424604 : Int) * 9 * 3597213073445711302912729 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH5)) = N3.frac (3672027987658227131424604) (32374917661011401726214561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32374917661011401726214561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32374917661011401726214561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3672027987658227131424604 : Int) * 32374917661011401726214561 = (3672027987658227131424604 : Int) * 32374917661011401726214561 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH5)) = q11EdgeS003G034082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 4 1 q11EdgeS003G034082F02LogH5 q11EdgeS003G034082F02LogH4 q11EdgeS003G034082F02LogH5_exact hBridge32
theorem q11EdgeS003G034082F02LogH3_exact : hsum (q11EdgeS003G034082F02LogY ^ 2) 3 3 = q11EdgeS003G034082F02LogH3 := by
  have hBridge1 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt2 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge6 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge8 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F02LogH3 = N3.frac (118809880321247637797824435717159359030591873189469) (815216339433430643967828488479465577405841584328783) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F02LogH4 = N3.frac (3672027987658227131424604) (32374917661011401726214561) := rfl
  have hInt19 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32374917661011401726214561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116459477061918663423975498354209368200834512046969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91440450704186012625625 : Int) * (3672027987658227131424604 : Int) * (116459477061918663423975498354209368200834512046969 : Int) = (335771894189853481978419623278570118536765877500 : Int) * 3597213073445711302912729 * 32374917661011401726214561 := rfl
  have hBridge23 : ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH4) = N3.frac (335771894189853481978419623278570118536765877500) (116459477061918663423975498354209368200834512046969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116459477061918663423975498354209368200834512046969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (815216339433430643967828488479465577405841584328783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116459477061918663423975498354209368200834512046969 + (335771894189853481978419623278570118536765877500 : Int) * 7) * (815216339433430643967828488479465577405841584328783 : Int) = (118809880321247637797824435717159359030591873189469 : Int) * 7 * 116459477061918663423975498354209368200834512046969 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH4)) = N3.frac (118809880321247637797824435717159359030591873189469) (815216339433430643967828488479465577405841584328783) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (815216339433430643967828488479465577405841584328783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (815216339433430643967828488479465577405841584328783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118809880321247637797824435717159359030591873189469 : Int) * 815216339433430643967828488479465577405841584328783 = (118809880321247637797824435717159359030591873189469 : Int) * 815216339433430643967828488479465577405841584328783 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH4)) = q11EdgeS003G034082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 3 2 q11EdgeS003G034082F02LogH4 q11EdgeS003G034082F02LogH3 q11EdgeS003G034082F02LogH4_exact hBridge32
theorem q11EdgeS003G034082F02LogH2_exact : hsum (q11EdgeS003G034082F02LogY ^ 2) 2 4 = q11EdgeS003G034082F02LogH2 := by
  have hBridge1 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt2 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge6 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge8 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F02LogH2 = N3.frac (2986827018919919684752586937725619114911521536198466118714469731287239494432) (14662534369482466312622505695522492335243867524728218548685700252141458894035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F02LogH3 = N3.frac (118809880321247637797824435717159359030591873189469) (815216339433430643967828488479465577405841584328783) := rfl
  have hInt19 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (815216339433430643967828488479465577405841584328783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2932506873896493262524501139104498467048773504945643709737140050428291778807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91440450704186012625625 : Int) * (118809880321247637797824435717159359030591873189469 : Int) * (2932506873896493262524501139104498467048773504945643709737140050428291778807 : Int) = (10864029004685284445617159724224129572549606250564481795465936171789543125 : Int) * 3597213073445711302912729 * 815216339433430643967828488479465577405841584328783 := rfl
  have hBridge23 : ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH3) = N3.frac (10864029004685284445617159724224129572549606250564481795465936171789543125) (2932506873896493262524501139104498467048773504945643709737140050428291778807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2932506873896493262524501139104498467048773504945643709737140050428291778807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14662534369482466312622505695522492335243867524728218548685700252141458894035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2932506873896493262524501139104498467048773504945643709737140050428291778807 + (10864029004685284445617159724224129572549606250564481795465936171789543125 : Int) * 5) * (14662534369482466312622505695522492335243867524728218548685700252141458894035 : Int) = (2986827018919919684752586937725619114911521536198466118714469731287239494432 : Int) * 5 * 2932506873896493262524501139104498467048773504945643709737140050428291778807 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH3)) = N3.frac (2986827018919919684752586937725619114911521536198466118714469731287239494432) (14662534369482466312622505695522492335243867524728218548685700252141458894035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14662534369482466312622505695522492335243867524728218548685700252141458894035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14662534369482466312622505695522492335243867524728218548685700252141458894035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2986827018919919684752586937725619114911521536198466118714469731287239494432 : Int) * 14662534369482466312622505695522492335243867524728218548685700252141458894035 = (2986827018919919684752586937725619114911521536198466118714469731287239494432 : Int) * 14662534369482466312622505695522492335243867524728218548685700252141458894035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH3)) = q11EdgeS003G034082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 2 3 q11EdgeS003G034082F02LogH3 q11EdgeS003G034082F02LogH2 q11EdgeS003G034082F02LogH3_exact hBridge32
theorem q11EdgeS003G034082F02LogH1_exact : hsum (q11EdgeS003G034082F02LogY ^ 2) 1 5 = q11EdgeS003G034082F02LogH1 := by
  have hBridge1 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt2 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge6 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge8 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F02LogH1 = N3.frac (3570907383340388713216832483815146084505209672294464189609861962470193340503974311677351866675182101) (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F02LogH2 = N3.frac (2986827018919919684752586937725619114911521536198466118714469731287239494432) (14662534369482466312622505695522492335243867524728218548685700252141458894035) := rfl
  have hInt19 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14662534369482466312622505695522492335243867524728218548685700252141458894035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91440450704186012625625 : Int) * (2986827018919919684752586937725619114911521536198466118714469731287239494432 : Int) * (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 : Int) = (54623361757095555758667026425549748705948903425956714679847338295822126183849501221909098777604000 : Int) * 3597213073445711302912729 * 14662534369482466312622505695522492335243867524728218548685700252141458894035 := rfl
  have hBridge23 : ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH2) = N3.frac (54623361757095555758667026425549748705948903425956714679847338295822126183849501221909098777604000) (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 + (54623361757095555758667026425549748705948903425956714679847338295822126183849501221909098777604000 : Int) * 3) * (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 : Int) = (3570907383340388713216832483815146084505209672294464189609861962470193340503974311677351866675182101 : Int) * 3 * 10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH2)) = N3.frac (3570907383340388713216832483815146084505209672294464189609861962470193340503974311677351866675182101) (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3570907383340388713216832483815146084505209672294464189609861962470193340503974311677351866675182101 : Int) * 10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 = (3570907383340388713216832483815146084505209672294464189609861962470193340503974311677351866675182101 : Int) * 10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH2)) = q11EdgeS003G034082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 1 4 q11EdgeS003G034082F02LogH2 q11EdgeS003G034082F02LogH1 q11EdgeS003G034082F02LogH2_exact hBridge32
theorem q11EdgeS003G034082F02LogH0_exact : hsum (q11EdgeS003G034082F02LogY ^ 2) 0 6 = q11EdgeS003G034082F02LogH0 := by
  have hBridge1 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt2 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge6 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge8 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082F02LogH0 = N3.frac (38272993937718602190054521590025822052103542924964227025654534676626371579927039931544961799331230457037321494096990207581012) (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082F02LogH1 = N3.frac (3570907383340388713216832483815146084505209672294464189609861962470193340503974311677351866675182101) (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303) := rfl
  have hInt19 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91440450704186012625625 : Int) * (3570907383340388713216832483815146084505209672294464189609861962470193340503974311677351866675182101 : Int) * (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 : Int) = (326525380555550678841340608086978321539017488910947699482248530873562280489735645437083758840437025605280894665632013938125 : Int) * 3597213073445711302912729 * 10548852064749879472374496372168789007397782306605522424790043872523113642960374431366328303692734303 := rfl
  have hBridge23 : ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH1) = N3.frac (326525380555550678841340608086978321539017488910947699482248530873562280489735645437083758840437025605280894665632013938125) (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 + (326525380555550678841340608086978321539017488910947699482248530873562280489735645437083758840437025605280894665632013938125 : Int) * 1) * (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 : Int) = (38272993937718602190054521590025822052103542924964227025654534676626371579927039931544961799331230457037321494096990207581012 : Int) * 1 * 37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH1)) = N3.frac (38272993937718602190054521590025822052103542924964227025654534676626371579927039931544961799331230457037321494096990207581012) (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38272993937718602190054521590025822052103542924964227025654534676626371579927039931544961799331230457037321494096990207581012 : Int) * 37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 = (38272993937718602190054521590025822052103542924964227025654534676626371579927039931544961799331230457037321494096990207581012 : Int) * 37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082F02LogY ^ 2) * q11EdgeS003G034082F02LogH1)) = q11EdgeS003G034082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 0 5 q11EdgeS003G034082F02LogH1 q11EdgeS003G034082F02LogH0 q11EdgeS003G034082F02LogH1_exact hBridge32
theorem q11EdgeS003G034082F02LogP0_exact : (q11EdgeS003G034082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082F02LogP0 := by
  have hBridge1 : q11EdgeS003G034082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082F02LogP1_exact : (q11EdgeS003G034082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082F02LogP1 := by
  have hBridge1 : q11EdgeS003G034082F02LogP1 = N3.frac (91440450704186012625625) (3597213073445711302912729) := rfl
  have hBridge2 : q11EdgeS003G034082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt4 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge8 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge10 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (91440450704186012625625 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1 * 3597213073445711302912729 := rfl
  have hBridge15 : (q11EdgeS003G034082F02LogP0 * (q11EdgeS003G034082F02LogY ^ 2)) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91440450704186012625625 : Int) * 3597213073445711302912729 = (91440450704186012625625 : Int) * 3597213073445711302912729 := rfl
  have hBridge19 : (q11EdgeS003G034082F02LogP0 * (q11EdgeS003G034082F02LogY ^ 2)) = q11EdgeS003G034082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 0 q11EdgeS003G034082F02LogP0 q11EdgeS003G034082F02LogP1 q11EdgeS003G034082F02LogP0_exact hBridge19
theorem q11EdgeS003G034082F02LogP2_exact : (q11EdgeS003G034082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082F02LogP2 := by
  have hBridge1 : q11EdgeS003G034082F02LogP2 = N3.frac (8361356024984672252263603440076891906406640625) (12939941895768740380441722039356596466759390227441) := rfl
  have hBridge2 : q11EdgeS003G034082F02LogP1 = N3.frac (91440450704186012625625) (3597213073445711302912729) := rfl
  have hBridge3 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt4 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge8 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge10 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge9.trans hBridge8
  have hInt11 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12939941895768740380441722039356596466759390227441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91440450704186012625625 : Int) * (91440450704186012625625 : Int) * (12939941895768740380441722039356596466759390227441 : Int) = (8361356024984672252263603440076891906406640625 : Int) * 3597213073445711302912729 * 3597213073445711302912729 := rfl
  have hBridge15 : (q11EdgeS003G034082F02LogP1 * (q11EdgeS003G034082F02LogY ^ 2)) = N3.frac (8361356024984672252263603440076891906406640625) (12939941895768740380441722039356596466759390227441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12939941895768740380441722039356596466759390227441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12939941895768740380441722039356596466759390227441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8361356024984672252263603440076891906406640625 : Int) * 12939941895768740380441722039356596466759390227441 = (8361356024984672252263603440076891906406640625 : Int) * 12939941895768740380441722039356596466759390227441 := rfl
  have hBridge19 : (q11EdgeS003G034082F02LogP1 * (q11EdgeS003G034082F02LogY ^ 2)) = q11EdgeS003G034082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 1 q11EdgeS003G034082F02LogP1 q11EdgeS003G034082F02LogP2 q11EdgeS003G034082F02LogP1_exact hBridge19
theorem q11EdgeS003G034082F02LogP3_exact : (q11EdgeS003G034082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082F02LogP3 := by
  have hBridge1 : q11EdgeS003G034082F02LogP3 = N3.frac (764566163422759633226699494761779487562825488863956260981592041015625) (46547728157087194643246049827055531222996404840407043011700635721083996489) := rfl
  have hBridge2 : q11EdgeS003G034082F02LogP2 = N3.frac (8361356024984672252263603440076891906406640625) (12939941895768740380441722039356596466759390227441) := rfl
  have hBridge3 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt4 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge8 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge10 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge9.trans hBridge8
  have hInt11 : (12939941895768740380441722039356596466759390227441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46547728157087194643246049827055531222996404840407043011700635721083996489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8361356024984672252263603440076891906406640625 : Int) * (91440450704186012625625 : Int) * (46547728157087194643246049827055531222996404840407043011700635721083996489 : Int) = (764566163422759633226699494761779487562825488863956260981592041015625 : Int) * 12939941895768740380441722039356596466759390227441 * 3597213073445711302912729 := rfl
  have hBridge15 : (q11EdgeS003G034082F02LogP2 * (q11EdgeS003G034082F02LogY ^ 2)) = N3.frac (764566163422759633226699494761779487562825488863956260981592041015625) (46547728157087194643246049827055531222996404840407043011700635721083996489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46547728157087194643246049827055531222996404840407043011700635721083996489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46547728157087194643246049827055531222996404840407043011700635721083996489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (764566163422759633226699494761779487562825488863956260981592041015625 : Int) * 46547728157087194643246049827055531222996404840407043011700635721083996489 = (764566163422759633226699494761779487562825488863956260981592041015625 : Int) * 46547728157087194643246049827055531222996404840407043011700635721083996489 := rfl
  have hBridge19 : (q11EdgeS003G034082F02LogP2 * (q11EdgeS003G034082F02LogY ^ 2)) = q11EdgeS003G034082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 2 q11EdgeS003G034082F02LogP2 q11EdgeS003G034082F02LogP3 q11EdgeS003G034082F02LogP2_exact hBridge19
theorem q11EdgeS003G034082F02LogP4_exact : (q11EdgeS003G034082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082F02LogP4 := by
  have hBridge1 : q11EdgeS003G034082F02LogP4 = N3.frac (69912274576547479113229435963645963819680424753798121646026684380458347581591919097900390625) (167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481) := rfl
  have hBridge2 : q11EdgeS003G034082F02LogP3 = N3.frac (764566163422759633226699494761779487562825488863956260981592041015625) (46547728157087194643246049827055531222996404840407043011700635721083996489) := rfl
  have hBridge3 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt4 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge8 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge10 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge9.trans hBridge8
  have hInt11 : (46547728157087194643246049827055531222996404840407043011700635721083996489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (764566163422759633226699494761779487562825488863956260981592041015625 : Int) * (91440450704186012625625 : Int) * (167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481 : Int) = (69912274576547479113229435963645963819680424753798121646026684380458347581591919097900390625 : Int) * 46547728157087194643246049827055531222996404840407043011700635721083996489 * 3597213073445711302912729 := rfl
  have hBridge15 : (q11EdgeS003G034082F02LogP3 * (q11EdgeS003G034082F02LogY ^ 2)) = N3.frac (69912274576547479113229435963645963819680424753798121646026684380458347581591919097900390625) (167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69912274576547479113229435963645963819680424753798121646026684380458347581591919097900390625 : Int) * 167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481 = (69912274576547479113229435963645963819680424753798121646026684380458347581591919097900390625 : Int) * 167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481 := rfl
  have hBridge19 : (q11EdgeS003G034082F02LogP3 * (q11EdgeS003G034082F02LogY ^ 2)) = q11EdgeS003G034082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 3 q11EdgeS003G034082F02LogP3 q11EdgeS003G034082F02LogP4 q11EdgeS003G034082F02LogP3_exact hBridge19
theorem q11EdgeS003G034082F02LogP5_exact : (q11EdgeS003G034082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082F02LogP5 := by
  have hBridge1 : q11EdgeS003G034082F02LogP5 = N3.frac (6392809897034306804126125405112820144818691012511490988998167603358438883370275729790917600636339283084869384765625) (602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649) := rfl
  have hBridge2 : q11EdgeS003G034082F02LogP4 = N3.frac (69912274576547479113229435963645963819680424753798121646026684380458347581591919097900390625) (167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481) := rfl
  have hBridge3 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt4 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge8 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge10 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge9.trans hBridge8
  have hInt11 : (167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69912274576547479113229435963645963819680424753798121646026684380458347581591919097900390625 : Int) * (91440450704186012625625 : Int) * (602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649 : Int) = (6392809897034306804126125405112820144818691012511490988998167603358438883370275729790917600636339283084869384765625 : Int) * 167442096265871102736103117018552206466631465184214641663334029722589105443815467164544893709408481 * 3597213073445711302912729 := rfl
  have hBridge15 : (q11EdgeS003G034082F02LogP4 * (q11EdgeS003G034082F02LogY ^ 2)) = N3.frac (6392809897034306804126125405112820144818691012511490988998167603358438883370275729790917600636339283084869384765625) (602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6392809897034306804126125405112820144818691012511490988998167603358438883370275729790917600636339283084869384765625 : Int) * 602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649 = (6392809897034306804126125405112820144818691012511490988998167603358438883370275729790917600636339283084869384765625 : Int) * 602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649 := rfl
  have hBridge19 : (q11EdgeS003G034082F02LogP4 * (q11EdgeS003G034082F02LogY ^ 2)) = q11EdgeS003G034082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 4 q11EdgeS003G034082F02LogP4 q11EdgeS003G034082F02LogP5 q11EdgeS003G034082F02LogP4_exact hBridge19
theorem q11EdgeS003G034082F02LogP6_exact : (q11EdgeS003G034082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082F02LogP6 := by
  have hBridge1 : q11EdgeS003G034082F02LogP6 = N3.frac (584561418250997990473575591214078163180974709021850956467840003245574232701431020033530823225491762861113090666774888110220432281494140625) (2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121) := rfl
  have hBridge2 : q11EdgeS003G034082F02LogP5 = N3.frac (6392809897034306804126125405112820144818691012511490988998167603358438883370275729790917600636339283084869384765625) (602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649) := rfl
  have hBridge3 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hInt4 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge8 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge10 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge9.trans hBridge8
  have hInt11 : (602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6392809897034306804126125405112820144818691012511490988998167603358438883370275729790917600636339283084869384765625 : Int) * (91440450704186012625625 : Int) * (2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121 : Int) = (584561418250997990473575591214078163180974709021850956467840003245574232701431020033530823225491762861113090666774888110220432281494140625 : Int) * 602324897732746849384336206062521329056579768826242528986861684853219195229163560096950445087155451292572073006846955454649 * 3597213073445711302912729 := rfl
  have hBridge15 : (q11EdgeS003G034082F02LogP5 * (q11EdgeS003G034082F02LogY ^ 2)) = N3.frac (584561418250997990473575591214078163180974709021850956467840003245574232701431020033530823225491762861113090666774888110220432281494140625) (2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (584561418250997990473575591214078163180974709021850956467840003245574232701431020033530823225491762861113090666774888110220432281494140625 : Int) * 2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121 = (584561418250997990473575591214078163180974709021850956467840003245574232701431020033530823225491762861113090666774888110220432281494140625 : Int) * 2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121 := rfl
  have hBridge19 : (q11EdgeS003G034082F02LogP5 * (q11EdgeS003G034082F02LogY ^ 2)) = q11EdgeS003G034082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02LogY ^ 2) 5 q11EdgeS003G034082F02LogP5 q11EdgeS003G034082F02LogP6 q11EdgeS003G034082F02LogP5_exact hBridge19
def q11EdgeS003G034082F02LogPositive : QI := ⟨((3456996784229 : Rat) / 1099511627776), ((3456996784425 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082F02LogPositive_exact : logPos q11EdgeS003G034082F02LogArgument q11EdgeS003G034082F02LogK = q11EdgeS003G034082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082F02LogArgument q11EdgeS003G034082F02LogK q11EdgeS003G034082F02LogDown q11EdgeS003G034082F02LogUp q11EdgeS003G034082F02LogY q11EdgeS003G034082F02LogH0 q11EdgeS003G034082F02LogP6 q11EdgeS003G034082F02LogPositive
    q11EdgeS003G034082F02LogDown_exact q11EdgeS003G034082F02LogUp_exact q11EdgeS003G034082F02LogY_exact q11EdgeS003G034082F02LogH0_exact q11EdgeS003G034082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F02LogDown = N3.frac (797120406501) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082F02LogUp = N3.frac (398560203251) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G034082F02LogY = N3.frac (-302391221275) (1896632034277) := rfl
  have hBridge7 : q11EdgeS003G034082F02LogH0 = N3.frac (38272993937718602190054521590025822052103542924964227025654534676626371579927039931544961799331230457037321494096990207581012) (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887) := rfl
  have hBridge8 : q11EdgeS003G034082F02LogP6 = N3.frac (584561418250997990473575591214078163180974709021850956467840003245574232701431020033530823225491762861113090666774888110220432281494140625) (2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (797120406501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797120406500 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1896632034277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1896632034276 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-302391221275 : Int) * 1 < (0 : Int) * 1896632034277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302391221274 rfl
  have hBridge16 : q11EdgeS003G034082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G034082F02LogY) = N3.frac (302391221275) (1896632034277) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-302391221275) (1896632034277))
  have hInt18 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-302391221275 : Int) * (38272993937718602190054521590025822052103542924964227025654534676626371579927039931544961799331230457037321494096990207581012 : Int) * (71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699 : Int) = (-11573417378677399403536476442443763189121417027834318295974035497106885698926088880295573396072992256151992064854796572172137982180430300 : Int) * 1896632034277 * 37946468557163051511213180981938843730564525436053279326172286145752809299437304286107878040490793431432040599431358193642887 := rfl
  have hBridge22 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogH0) = N3.frac (-11573417378677399403536476442443763189121417027834318295974035497106885698926088880295573396072992256151992064854796572172137982180430300) (71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11573417378677399403536476442443763189121417027834318295974035497106885698926088880295573396072992256151992064854796572172137982180430300 : Int) * (71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699 : Int) = (-23146834757354798807072952884887526378242834055668636591948070994213771397852177760591146792145984512303984129709593144344275964360860600 : Int) * 1 * 71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogH0)) = N3.frac (-23146834757354798807072952884887526378242834055668636591948070994213771397852177760591146792145984512303984129709593144344275964360860600) (71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4109415552504732624781981946715576492683001420547121688413568698379015983917454033717423910509741328812101198429709396190021550635223408935819843959585112726517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (302391221275 : Int) * (584561418250997990473575591214078163180974709021850956467840003245574232701431020033530823225491762861113090666774888110220432281494140625 : Int) * (4109415552504732624781981946715576492683001420547121688413568698379015983917454033717423910509741328812101198429709396190021550635223408935819843959585112726517 : Int) = (176766241175165356826875338643255255737603681106005271387336998842729155965256768588108377085512588884024675692615862481151033327059447765350341796875 : Int) * 1896632034277 * 2166690996586088041750135049733526268125245977088895121319006863180320554902377674387347870084770469925860051280904476163250868480271022548164327121 := rfl
  have hBridge32 : ((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) = N3.frac (176766241175165356826875338643255255737603681106005271387336998842729155965256768588108377085512588884024675692615862481151033327059447765350341796875) (4109415552504732624781981946715576492683001420547121688413568698379015983917454033717423910509741328812101198429709396190021550635223408935819843959585112726517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1896632034277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-302391221275 : Int) * (-302391221275 : Int) * (3597213073445711302912729 : Int) = (91440450704186012625625 : Int) * 1896632034277 * 1896632034277 := rfl
  have hBridge37 : (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) = N3.frac (91440450704186012625625) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G034082F02LogY ^ 2) = (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogY) := pow_two q11EdgeS003G034082F02LogY
  have hBridge39 : (q11EdgeS003G034082F02LogY ^ 2) = N3.frac (91440450704186012625625) (3597213073445711302912729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3597213073445711302912729 - (91440450704186012625625 : Int) * 1) * (3597213073445711302912729 : Int) = (3505772622741525290287104 : Int) * 1 * 3597213073445711302912729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2)) = N3.frac (3505772622741525290287104) (3597213073445711302912729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4109415552504732624781981946715576492683001420547121688413568698379015983917454033717423910509741328812101198429709396190021550635223408935819843959585112726517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3597213073445711302912729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4004955015255577273366550717261597965323253756196037966555428961005098008381071693668919232369775763671680935678577133412738887965410011808246937858455101243392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3505772622741525290287104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (176766241175165356826875338643255255737603681106005271387336998842729155965256768588108377085512588884024675692615862481151033327059447765350341796875 : Int) * 3597213073445711302912729 * (4004955015255577273366550717261597965323253756196037966555428961005098008381071693668919232369775763671680935678577133412738887965410011808246937858455101243392 : Int) = (176766241175165356826875338643255255737603681106005271387336998842729155965256768588108377085512588884024675692615862481151033327059447765350341796875 : Int) * 4109415552504732624781981946715576492683001420547121688413568698379015983917454033717423910509741328812101198429709396190021550635223408935819843959585112726517 * (3505772622741525290287104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) / ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2))) = N3.frac (176766241175165356826875338643255255737603681106005271387336998842729155965256768588108377085512588884024675692615862481151033327059447765350341796875) (4004955015255577273366550717261597965323253756196037966555428961005098008381071693668919232369775763671680935678577133412738887965410011808246937858455101243392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4004955015255577273366550717261597965323253756196037966555428961005098008381071693668919232369775763671680935678577133412738887965410011808246937858455101243392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2002477507627788636683275358630798982661626878098018983277714480502549004190535846834459616184887881835840467839288566706369443982705005904123468929227550621696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (176766241175165356826875338643255255737603681106005271387336998842729155965256768588108377085512588884024675692615862481151033327059447765350341796875 : Int) * (2002477507627788636683275358630798982661626878098018983277714480502549004190535846834459616184887881835840467839288566706369443982705005904123468929227550621696 : Int) = (176766241175165356826875338643255255737603681106005271387336998842729155965256768588108377085512588884024675692615862481151033327059447765350341796875 : Int) * 1 * 4004955015255577273366550717261597965323253756196037966555428961005098008381071693668919232369775763671680935678577133412738887965410011808246937858455101243392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) / ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2)))) = N3.frac (176766241175165356826875338643255255737603681106005271387336998842729155965256768588108377085512588884024675692615862481151033327059447765350341796875) (2002477507627788636683275358630798982661626878098018983277714480502549004190535846834459616184887881835840467839288566706369443982705005904123468929227550621696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G034082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G034082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G034082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G034082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((398560203251 : Int) * 1099511627776 - (797120406501 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G034082F02LogUp - q11EdgeS003G034082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (797120406501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (797120406501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (797120406501 : Int) = (1 : Int) * 1099511627776 * (797120406501 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G034082F02LogUp - q11EdgeS003G034082F02LogDown) / q11EdgeS003G034082F02LogDown) = N3.frac (1) (797120406501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2002477507627788636683275358630798982661626878098018983277714480502549004190535846834459616184887881835840467839288566706369443982705005904123468929227550621696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23146834757354798807072952884887526378242834055668636591948070994213771397852177760591146792145984512303984129709593144344275964360860600 : Int) * 2002477507627788636683275358630798982661626878098018983277714480502549004190535846834459616184887881835840467839288566706369443982705005904123468929227550621696 - (176766241175165356826875338643255255737603681106005271387336998842729155965256768588108377085512588884024675692615862481151033327059447765350341796875 : Int) * 71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699) * (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 : Int) = (-13524589936288162758150099800867152965170856500510384912387698275583169214193387030048142986008837497250216233213249788471580370435337857245753240995096264684775 : Int) * 71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699 * 2002477507627788636683275358630798982661626878098018983277714480502549004190535846834459616184887881835840467839288566706369443982705005904123468929227550621696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) / ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2))))) = N3.frac (-13524589936288162758150099800867152965170856500510384912387698275583169214193387030048142986008837497250216233213249788471580370435337857245753240995096264684775) (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G034082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13524589936288162758150099800867152965170856500510384912387698275583169214193387030048142986008837497250216233213249788471580370435337857245753240995096264684775 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616) * (4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000 : Int) = (12609160624612539736927938971677061780065697428722831805290867259487524385306629337949329624263382710308916038693521876313501886810221378927000337478318285822963357078494332361 : Int) * 42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) / ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2))))) + ((q11EdgeS003G034082F02LogK : Rat) * L2.lo)) = N3.frac (12609160624612539736927938971677061780065697428722831805290867259487524385306629337949329624263382710308916038693521876313501886810221378927000337478318285822963357078494332361) (4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2002477507627788636683275358630798982661626878098018983277714480502549004190535846834459616184887881835840467839288566706369443982705005904123468929227550621696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23146834757354798807072952884887526378242834055668636591948070994213771397852177760591146792145984512303984129709593144344275964360860600 : Int) * 2002477507627788636683275358630798982661626878098018983277714480502549004190535846834459616184887881835840467839288566706369443982705005904123468929227550621696 + (176766241175165356826875338643255255737603681106005271387336998842729155965256768588108377085512588884024675692615862481151033327059447765350341796875 : Int) * 71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699) * (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 : Int) = (-13524589928863980628793154814138388742154135759531030305935476877315015262798762479507358705308285659658687500084213409381714146226994457509256434850381909216025 : Int) * 71970487853200375447693194521990837580305803559392841646555050880398894425179417659581835958611870121346740475376751380233960860081237699 * 2002477507627788636683275358630798982661626878098018983277714480502549004190535846834459616184887881835840467839288566706369443982705005904123468929227550621696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) / ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2))))) = N3.frac (-13524589928863980628793154814138388742154135759531030305935476877315015262798762479507358705308285659658687500084213409381714146226994457509256434850381909216025) (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (797120406501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13524589928863980628793154814138388742154135759531030305935476877315015262798762479507358705308285659658687500084213409381714146226994457509256434850381909216025 : Int) * 797120406501 + (1 : Int) * 42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616) * (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 : Int) = (-13524589928811225703292284693778663749452061391493643861141178398639651297427894552639612176407126603193130202295868440538118602255695859497933905089032398064409 : Int) * 42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 * 797120406501 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) / ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2))))) + ((q11EdgeS003G034082F02LogUp - q11EdgeS003G034082F02LogDown) / q11EdgeS003G034082F02LogDown)) = N3.frac (-13524589928811225703292284693778663749452061391493643861141178398639651297427894552639612176407126603193130202295868440538118602255695859497933905089032398064409) (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G034082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13524589928811225703292284693778663749452061391493643861141178398639651297427894552639612176407126603193130202295868440538118602255695859497933905089032398064409 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616) * (4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000 : Int) = (12609160625325596020408399638847529826499197625339288308627391335867663727615594305473028283687374596254684804201867916612557464784804746966321104644861091708306809936233675319 : Int) * 42052027660183561370348782531246778635894164440058398648832004090553529088001252783523651939882645518552649824625059900833758323636805123986592847513778563055616 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) / ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2))))) + ((q11EdgeS003G034082F02LogUp - q11EdgeS003G034082F02LogDown) / q11EdgeS003G034082F02LogDown)) + ((q11EdgeS003G034082F02LogK : Rat) * L2.hi)) = N3.frac (12609160625325596020408399638847529826499197625339288308627391335867663727615594305473028283687374596254684804201867916612557464784804746966321104644861091708306809936233675319) (4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3456996784229 : Int) * 4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000 ≤ (12609160624612539736927938971677061780065697428722831805290867259487524385306629337949329624263382710308916038693521876313501886810221378927000337478318285822963357078494332361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1284257496522595993185347765809167865013841866352255516058066369106176616852044612186900406109761244155761082122131543267371530178217267860507971004111374976835177433463259136 rfl
  have hInt115 : (12609160624612539736927938971677061780065697428722831805290867259487524385306629337949329624263382710308916038693521876313501886810221378927000337478318285822963357078494332361 : Int) * 1099511627776 < ((3456996784229 : Int)+1) * 4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2726136376709631462940749201053203449597036547807366547467324645999407440765262362560151971579852624419587755217752251596687758193517839941558149860163466623164822566536740863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) / ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2))))) + ((q11EdgeS003G034082F02LogK : Rat) * L2.lo))) = N3.frac (3456996784229) 1099511627776 := root129_rdn_cert (3456996784229 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3456996784425 : Int)-1) * 4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000 < (12609160625325596020408399638847529826499197625339288308627391335867663727615594305473028283687374596254684804201867916612557464784804746966321104644861091708306809936233675319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3271127161744448899540725037539314034868688637868715463148780443345423141218073415894047820683409495742336683543483919102462446019941527144190187846889935414139112700766060543 rfl
  have hInt119 : (12609160625325596020408399638847529826499197625339288308627391335867663727615594305473028283687374596254684804201867916612557464784804746966321104644861091708306809936233675319 : Int) * 1099511627776 ≤ (3456996784425 : Int) * 4010393873232227456126096966862371314610878414159622063525391015105584057617306974747052377689613868575348837339883794864059288371735107802066120864274841600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739266711487778556585371929323057279742189776290906600376610571760160916399233558853004557006204372833012153796399875761596842351793580657875933017384906185860887299233939456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) / ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2))))) + ((q11EdgeS003G034082F02LogUp - q11EdgeS003G034082F02LogDown) / q11EdgeS003G034082F02LogDown)) + ((q11EdgeS003G034082F02LogK : Rat) * L2.hi))) = N3.frac (3456996784425) 1099511627776 := root129_rup_cert (3456996784425 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G034082F02LogPositive.lo = N3.frac (3456996784229) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G034082F02LogPositive.hi = N3.frac (3456996784425) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3456996784229 : Int) * 1099511627776 = (3456996784229 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) / ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2))))) + ((q11EdgeS003G034082F02LogK : Rat) * L2.lo))) = q11EdgeS003G034082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3456996784425 : Int) * 1099511627776 = (3456996784425 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G034082F02LogY * q11EdgeS003G034082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082F02LogY) * q11EdgeS003G034082F02LogP6) / ((1 : Rat) - (q11EdgeS003G034082F02LogY ^ 2))))) + ((q11EdgeS003G034082F02LogUp - q11EdgeS003G034082F02LogDown) / q11EdgeS003G034082F02LogDown)) + ((q11EdgeS003G034082F02LogK : Rat) * L2.hi))) = q11EdgeS003G034082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G034082F02LogValue : QI := ⟨((3456996784229 : Rat) / 1099511627776), ((3456996784425 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082F02LogValue_exact : logI q11EdgeS003G034082F02LogArgument = q11EdgeS003G034082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082F02LogArgument q11EdgeS003G034082F02LogK q11EdgeS003G034082F02LogPositive q11EdgeS003G034082F02LogValue q11EdgeS003G034082F02LogK_exact q11EdgeS003G034082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F02LogArgument = N3.frac (39674537764135046972652700709621547873283241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (39674537764135046972652700709621547873283241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39674537764135046972652700709621547873283240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082F02LogPositive.lo = N3.frac (3456996784229) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G034082F02LogPositive.hi = N3.frac (3456996784425) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G034082F02LogValue.lo = N3.frac (3456996784229) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G034082F02LogValue.hi = N3.frac (3456996784425) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3456996784229 : Int) * 1099511627776 = (3456996784229 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G034082F02LogPositive.lo = q11EdgeS003G034082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3456996784425 : Int) * 1099511627776 = (3456996784425 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G034082F02LogPositive.hi = q11EdgeS003G034082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082F02AtanMagnitude : Rat := ((6268659695702920162829 : Rat) / 615177522025000000000)
def q11EdgeS003G034082F02AtanReduced : Rat := ((615177522025000000000 : Rat) / 6268659695702920162829)
def q11EdgeS003G034082F02AtanRatio : Rat := ((615177522025000000000 : Rat) / 6268659695702920162829)
def q11EdgeS003G034082F02AtanDown : Rat := ((107901030115 : Rat) / 1099511627776)
def q11EdgeS003G034082F02AtanUp : Rat := ((26975257529 : Rat) / 274877906944)
def q11EdgeS003G034082F02AtanIndex : Nat := 0
theorem q11EdgeS003G034082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082F02AtanArgument = q11EdgeS003G034082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082F02AtanArgument = N3.frac (6268659695702920162829) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (6268659695702920162829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6268659695702920162829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082F02AtanMagnitude = N3.frac (6268659695702920162829) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6268659695702920162829 : Int) * 615177522025000000000 = (6268659695702920162829 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082F02AtanArgument = q11EdgeS003G034082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082F02AtanMagnitude = q11EdgeS003G034082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G034082F02AtanMagnitude = N3.frac (6268659695702920162829) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (1 : Int) * 615177522025000000000 < (6268659695702920162829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5653482173677920162828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6268659695702920162829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6268659695702920162829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 615177522025000000000 * (6268659695702920162829 : Int) = (615177522025000000000 : Int) * 1 * (6268659695702920162829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082F02AtanMagnitude) = N3.frac (615177522025000000000) (6268659695702920162829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082F02AtanReduced = N3.frac (615177522025000000000) (6268659695702920162829) := rfl
  have hInt14 : (6268659695702920162829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6268659695702920162829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615177522025000000000 : Int) * 6268659695702920162829 = (615177522025000000000 : Int) * 6268659695702920162829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082F02AtanMagnitude) = q11EdgeS003G034082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082F02AtanIndex_exact : atIdx q11EdgeS003G034082F02AtanReduced = q11EdgeS003G034082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G034082F02AtanReduced = N3.frac (615177522025000000000) (6268659695702920162829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6268659695702920162829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6268659695702920162828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (615177522025000000000 : Int) * 8 < (1 : Int) * 6268659695702920162829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1347239519502920162828 rfl
  have hBridge13 : q11EdgeS003G034082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G034082F02AtanIndex]
theorem q11EdgeS003G034082F02AtanRatio_exact : (q11EdgeS003G034082F02AtanReduced - (q11EdgeS003G034082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082F02AtanReduced * ((q11EdgeS003G034082F02AtanIndex : Rat) / 4)) = q11EdgeS003G034082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G034082F02AtanReduced = N3.frac (615177522025000000000) (6268659695702920162829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G034082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G034082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G034082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6268659695702920162829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6268659695702920162829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((615177522025000000000 : Int) * 1 - (0 : Int) * 6268659695702920162829) * (6268659695702920162829 : Int) = (615177522025000000000 : Int) * 6268659695702920162829 * 1 := rfl
  have hBridge16 : (q11EdgeS003G034082F02AtanReduced - ((q11EdgeS003G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (615177522025000000000) (6268659695702920162829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6268659695702920162829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615177522025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6268659695702920162829 * 1 := rfl
  have hBridge22 : (q11EdgeS003G034082F02AtanReduced * ((q11EdgeS003G034082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082F02AtanReduced * ((q11EdgeS003G034082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6268659695702920162829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6268659695702920162829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (615177522025000000000 : Int) * 1 * (6268659695702920162829 : Int) = (615177522025000000000 : Int) * 6268659695702920162829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082F02AtanReduced - ((q11EdgeS003G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082F02AtanReduced * ((q11EdgeS003G034082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (615177522025000000000) (6268659695702920162829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082F02AtanRatio = N3.frac (615177522025000000000) (6268659695702920162829) := rfl
  have hInt35 : (6268659695702920162829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6268659695702920162829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (615177522025000000000 : Int) * 6268659695702920162829 = (615177522025000000000 : Int) * 6268659695702920162829 := rfl
  have hBridge38 : ((q11EdgeS003G034082F02AtanReduced - ((q11EdgeS003G034082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082F02AtanReduced * ((q11EdgeS003G034082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082F02AtanDown_exact : rdn q11EdgeS003G034082F02AtanRatio = q11EdgeS003G034082F02AtanDown := by
  have hBridge1 : q11EdgeS003G034082F02AtanRatio = N3.frac (615177522025000000000) (6268659695702920162829) := rfl
  have hInt2 : 0 < (6268659695702920162829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107901030115 : Int) * 6268659695702920162829 ≤ (615177522025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6186317183547367404665 rfl
  have hInt4 : (615177522025000000000 : Int) * 1099511627776 < ((107901030115 : Int)+1) * 6268659695702920162829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82342512155552758163 rfl
  have hBridge5 : (rdn q11EdgeS003G034082F02AtanRatio) = N3.frac (107901030115) 1099511627776 := root129_rdn_cert (107901030115 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107901030115 : Int) * 1099511627776 = (107901030115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082F02AtanRatio) = q11EdgeS003G034082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082F02AtanUp_exact : rup q11EdgeS003G034082F02AtanRatio = q11EdgeS003G034082F02AtanUp := by
  have hBridge1 : q11EdgeS003G034082F02AtanRatio = N3.frac (615177522025000000000) (6268659695702920162829) := rfl
  have hInt2 : 0 < (6268659695702920162829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107901030116 : Int)-1) * 6268659695702920162829 < (615177522025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6186317183547367404664 rfl
  have hInt4 : (615177522025000000000 : Int) * 1099511627776 ≤ (107901030116 : Int) * 6268659695702920162829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82342512155552758164 rfl
  have hBridge5 : (rup q11EdgeS003G034082F02AtanRatio) = N3.frac (107901030116) 1099511627776 := root129_rup_cert (107901030116 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082F02AtanUp = N3.frac (26975257529) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107901030116 : Int) * 274877906944 = (26975257529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082F02AtanRatio) = q11EdgeS003G034082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082F02AtanH0 : Rat := ((1783787507054662580644770591788675757466690891029205773880177669190342675432223172426759433095034219508611249604679875495593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G034082F02AtanH1 : Rat := ((490581366176517980936146327501010303266004251369614640622244778259860159017144896317172909026247071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G034082F02AtanH2 : Rat := ((1216064824636730466766279663706720466333431862157169186792129017306626920893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G034082F02AtanH3 : Rat := ((143613420734370860594996896194525748433599920018799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G034082F02AtanH4 : Rat := ((13193400325062017689548911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G034082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082F02AtanP1 : Rat := ((11642632299878136913225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G034082F02AtanP2 : Rat := ((135550886870165675779486214946918331179900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G034082F02AtanP3 : Rat := ((1578169133751718153692486675639592103680215516803773081999748265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G034082F02AtanP4 : Rat := ((18374042931288453394584497426452367894713227155744414345985858079495460174077984875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G034082F02AtanP5 : Rat := ((213922225711166510520690934657901418937521688631549386944537558614383382830019579317722143665700634703603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G034082F02AtanP6 : Rat := ((2490617814726648463311545073607215600534649998456840857640520254543042984902380112851991071198182042841802924371121875870195556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G034082F02AtanH6_exact : hsum (-q11EdgeS003G034082F02AtanDown ^ 2) 6 0 = q11EdgeS003G034082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge8 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (-11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082F02AtanH5_exact : hsum (-q11EdgeS003G034082F02AtanDown ^ 2) 5 1 = q11EdgeS003G034082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge8 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (-11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11642632299878136913225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH6)) = q11EdgeS003G034082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F02AtanDown ^ 2) 5 0 q11EdgeS003G034082F02AtanH6 q11EdgeS003G034082F02AtanH5 q11EdgeS003G034082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_038d7065be199b5f : q11EdgeS003G034082F02AtanH4 = N3.frac (13193400325062017689548911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanH4_exact : hsum (-q11EdgeS003G034082F02AtanDown ^ 2) 4 2 = q11EdgeS003G034082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge8 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (-11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F02AtanH4 = N3.frac (13193400325062017689548911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_038d7065be199b5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11642632299878136913225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11642632299878136913225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH5) = N3.frac (-11642632299878136913225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11642632299878136913225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13193400325062017689548911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH5)) = N3.frac (13193400325062017689548911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13193400325062017689548911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13193400325062017689548911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH5)) = q11EdgeS003G034082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F02AtanDown ^ 2) 4 1 q11EdgeS003G034082F02AtanH5 q11EdgeS003G034082F02AtanH4 q11EdgeS003G034082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e540c748d7eb3f3e : q11EdgeS003G034082F02AtanH3 = N3.frac (143613420734370860594996896194525748433599920018799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanH3_exact : hsum (-q11EdgeS003G034082F02AtanDown ^ 2) 3 3 = q11EdgeS003G034082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge8 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (-11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F02AtanH3 = N3.frac (143613420734370860594996896194525748433599920018799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e540c748d7eb3f3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F02AtanH4 = N3.frac (13193400325062017689548911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_038d7065be199b5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11642632299878136913225 : Int) * (13193400325062017689548911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-153605908769789758166843177769467216048200247975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH4) = N3.frac (-153605908769789758166843177769467216048200247975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-153605908769789758166843177769467216048200247975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143613420734370860594996896194525748433599920018799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH4)) = N3.frac (143613420734370860594996896194525748433599920018799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143613420734370860594996896194525748433599920018799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143613420734370860594996896194525748433599920018799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH4)) = q11EdgeS003G034082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F02AtanDown ^ 2) 3 2 q11EdgeS003G034082F02AtanH4 q11EdgeS003G034082F02AtanH3 q11EdgeS003G034082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9d384e5b098e6819 : q11EdgeS003G034082F02AtanH2 = N3.frac (1216064824636730466766279663706720466333431862157169186792129017306626920893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanH2_exact : hsum (-q11EdgeS003G034082F02AtanDown ^ 2) 2 4 = q11EdgeS003G034082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge8 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (-11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F02AtanH2 = N3.frac (1216064824636730466766279663706720466333431862157169186792129017306626920893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d384e5b098e6819
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F02AtanH3 = N3.frac (143613420734370860594996896194525748433599920018799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e540c748d7eb3f3e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11642632299878136913225 : Int) * (143613420734370860594996896194525748433599920018799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1672038250937974726989100861624413027002895675526950237228816037831716775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH3) = N3.frac (-1672038250937974726989100861624413027002895675526950237228816037831716775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1672038250937974726989100861624413027002895675526950237228816037831716775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216064824636730466766279663706720466333431862157169186792129017306626920893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH3)) = N3.frac (1216064824636730466766279663706720466333431862157169186792129017306626920893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216064824636730466766279663706720466333431862157169186792129017306626920893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216064824636730466766279663706720466333431862157169186792129017306626920893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH3)) = q11EdgeS003G034082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F02AtanDown ^ 2) 2 3 q11EdgeS003G034082F02AtanH3 q11EdgeS003G034082F02AtanH2 q11EdgeS003G034082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee19ae564812a51b : q11EdgeS003G034082F02AtanH1 = N3.frac (490581366176517980936146327501010303266004251369614640622244778259860159017144896317172909026247071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanH1_exact : hsum (-q11EdgeS003G034082F02AtanDown ^ 2) 1 5 = q11EdgeS003G034082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge8 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (-11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F02AtanH1 = N3.frac (490581366176517980936146327501010303266004251369614640622244778259860159017144896317172909026247071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee19ae564812a51b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F02AtanH2 = N3.frac (1216064824636730466766279663706720466333431862157169186792129017306626920893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d384e5b098e6819
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11642632299878136913225 : Int) * (1216064824636730466766279663706720466333431862157169186792129017306626920893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2831639121212248097103686624156235207220493294772149235521833147072597638183070738131333056101985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH2) = N3.frac (-2831639121212248097103686624156235207220493294772149235521833147072597638183070738131333056101985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2831639121212248097103686624156235207220493294772149235521833147072597638183070738131333056101985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490581366176517980936146327501010303266004251369614640622244778259860159017144896317172909026247071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH2)) = N3.frac (490581366176517980936146327501010303266004251369614640622244778259860159017144896317172909026247071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490581366176517980936146327501010303266004251369614640622244778259860159017144896317172909026247071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490581366176517980936146327501010303266004251369614640622244778259860159017144896317172909026247071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH2)) = q11EdgeS003G034082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F02AtanDown ^ 2) 1 4 q11EdgeS003G034082F02AtanH2 q11EdgeS003G034082F02AtanH1 q11EdgeS003G034082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bdfd4d11cb172265 : q11EdgeS003G034082F02AtanH0 = N3.frac (1783787507054662580644770591788675757466690891029205773880177669190342675432223172426759433095034219508611249604679875495593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanH0_exact : hsum (-q11EdgeS003G034082F02AtanDown ^ 2) 0 6 = q11EdgeS003G034082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge8 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (-11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082F02AtanH0 = N3.frac (1783787507054662580644770591788675757466690891029205773880177669190342675432223172426759433095034219508611249604679875495593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bdfd4d11cb172265
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082F02AtanH1 = N3.frac (490581366176517980936146327501010303266004251369614640622244778259860159017144896317172909026247071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee19ae564812a51b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11642632299878136913225 : Int) * (490581366176517980936146327501010303266004251369614640622244778259860159017144896317172909026247071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5711658459565071986781394409411471443795223401446120511469264892326126625447775451584796728101297676469648572434137413975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH1) = N3.frac (-5711658459565071986781394409411471443795223401446120511469264892326126625447775451584796728101297676469648572434137413975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5711658459565071986781394409411471443795223401446120511469264892326126625447775451584796728101297676469648572434137413975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1783787507054662580644770591788675757466690891029205773880177669190342675432223172426759433095034219508611249604679875495593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH1)) = N3.frac (1783787507054662580644770591788675757466690891029205773880177669190342675432223172426759433095034219508611249604679875495593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1783787507054662580644770591788675757466690891029205773880177669190342675432223172426759433095034219508611249604679875495593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1783787507054662580644770591788675757466690891029205773880177669190342675432223172426759433095034219508611249604679875495593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082F02AtanDown ^ 2)) * q11EdgeS003G034082F02AtanH1)) = q11EdgeS003G034082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082F02AtanDown ^ 2) 0 5 q11EdgeS003G034082F02AtanH1 q11EdgeS003G034082F02AtanH0 q11EdgeS003G034082F02AtanH1_exact hBridge33
theorem q11EdgeS003G034082F02AtanP0_exact : (q11EdgeS003G034082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G034082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_57ac0e0ba51694af : q11EdgeS003G034082F02AtanP1 = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanP1_exact : (q11EdgeS003G034082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G034082F02AtanP1 = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_57ac0e0ba51694af
  have hBridge2 : q11EdgeS003G034082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge10 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11642632299878136913225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F02AtanP0 * (q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11642632299878136913225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11642632299878136913225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F02AtanP0 * (q11EdgeS003G034082F02AtanDown ^ 2)) = q11EdgeS003G034082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02AtanDown ^ 2) 0 q11EdgeS003G034082F02AtanP0 q11EdgeS003G034082F02AtanP1 q11EdgeS003G034082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a68d3b4170b94ab3 : q11EdgeS003G034082F02AtanP2 = N3.frac (135550886870165675779486214946918331179900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanP2_exact : (q11EdgeS003G034082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G034082F02AtanP2 = N3.frac (135550886870165675779486214946918331179900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a68d3b4170b94ab3
  have hBridge2 : q11EdgeS003G034082F02AtanP1 = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_57ac0e0ba51694af
  have hBridge3 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge10 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11642632299878136913225 : Int) * (11642632299878136913225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (135550886870165675779486214946918331179900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F02AtanP1 * (q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (135550886870165675779486214946918331179900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135550886870165675779486214946918331179900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (135550886870165675779486214946918331179900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F02AtanP1 * (q11EdgeS003G034082F02AtanDown ^ 2)) = q11EdgeS003G034082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02AtanDown ^ 2) 1 q11EdgeS003G034082F02AtanP1 q11EdgeS003G034082F02AtanP2 q11EdgeS003G034082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8a0bc8df07f1f40 : q11EdgeS003G034082F02AtanP3 = N3.frac (1578169133751718153692486675639592103680215516803773081999748265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanP3_exact : (q11EdgeS003G034082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G034082F02AtanP3 = N3.frac (1578169133751718153692486675639592103680215516803773081999748265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8a0bc8df07f1f40
  have hBridge2 : q11EdgeS003G034082F02AtanP2 = N3.frac (135550886870165675779486214946918331179900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a68d3b4170b94ab3
  have hBridge3 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge10 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135550886870165675779486214946918331179900625 : Int) * (11642632299878136913225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1578169133751718153692486675639592103680215516803773081999748265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F02AtanP2 * (q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (1578169133751718153692486675639592103680215516803773081999748265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1578169133751718153692486675639592103680215516803773081999748265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1578169133751718153692486675639592103680215516803773081999748265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F02AtanP2 * (q11EdgeS003G034082F02AtanDown ^ 2)) = q11EdgeS003G034082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02AtanDown ^ 2) 2 q11EdgeS003G034082F02AtanP2 q11EdgeS003G034082F02AtanP3 q11EdgeS003G034082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_47deaff69015f9fc : q11EdgeS003G034082F02AtanP4 = N3.frac (18374042931288453394584497426452367894713227155744414345985858079495460174077984875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanP4_exact : (q11EdgeS003G034082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G034082F02AtanP4 = N3.frac (18374042931288453394584497426452367894713227155744414345985858079495460174077984875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47deaff69015f9fc
  have hBridge2 : q11EdgeS003G034082F02AtanP3 = N3.frac (1578169133751718153692486675639592103680215516803773081999748265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8a0bc8df07f1f40
  have hBridge3 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge10 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1578169133751718153692486675639592103680215516803773081999748265625 : Int) * (11642632299878136913225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18374042931288453394584497426452367894713227155744414345985858079495460174077984875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F02AtanP3 * (q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (18374042931288453394584497426452367894713227155744414345985858079495460174077984875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18374042931288453394584497426452367894713227155744414345985858079495460174077984875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18374042931288453394584497426452367894713227155744414345985858079495460174077984875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F02AtanP3 * (q11EdgeS003G034082F02AtanDown ^ 2)) = q11EdgeS003G034082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02AtanDown ^ 2) 3 q11EdgeS003G034082F02AtanP3 q11EdgeS003G034082F02AtanP4 q11EdgeS003G034082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ef5d5cee9ec5767 : q11EdgeS003G034082F02AtanP5 = N3.frac (213922225711166510520690934657901418937521688631549386944537558614383382830019579317722143665700634703603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanP5_exact : (q11EdgeS003G034082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G034082F02AtanP5 = N3.frac (213922225711166510520690934657901418937521688631549386944537558614383382830019579317722143665700634703603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ef5d5cee9ec5767
  have hBridge2 : q11EdgeS003G034082F02AtanP4 = N3.frac (18374042931288453394584497426452367894713227155744414345985858079495460174077984875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47deaff69015f9fc
  have hBridge3 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge10 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18374042931288453394584497426452367894713227155744414345985858079495460174077984875390625 : Int) * (11642632299878136913225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (213922225711166510520690934657901418937521688631549386944537558614383382830019579317722143665700634703603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F02AtanP4 * (q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (213922225711166510520690934657901418937521688631549386944537558614383382830019579317722143665700634703603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213922225711166510520690934657901418937521688631549386944537558614383382830019579317722143665700634703603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (213922225711166510520690934657901418937521688631549386944537558614383382830019579317722143665700634703603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F02AtanP4 * (q11EdgeS003G034082F02AtanDown ^ 2)) = q11EdgeS003G034082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02AtanDown ^ 2) 4 q11EdgeS003G034082F02AtanP4 q11EdgeS003G034082F02AtanP5 q11EdgeS003G034082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0c3c5be1e12e60aa : q11EdgeS003G034082F02AtanP6 = N3.frac (2490617814726648463311545073607215600534649998456840857640520254543042984902380112851991071198182042841802924371121875870195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanP6_exact : (q11EdgeS003G034082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G034082F02AtanP6 = N3.frac (2490617814726648463311545073607215600534649998456840857640520254543042984902380112851991071198182042841802924371121875870195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0c3c5be1e12e60aa
  have hBridge2 : q11EdgeS003G034082F02AtanP5 = N3.frac (213922225711166510520690934657901418937521688631549386944537558614383382830019579317722143665700634703603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ef5d5cee9ec5767
  have hBridge3 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107901030115 : Int) * (107901030115 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11642632299878136913225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082F02AtanDown ^ 2) = (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanDown) := pow_two q11EdgeS003G034082F02AtanDown
  have hBridge10 : (q11EdgeS003G034082F02AtanDown ^ 2) = N3.frac (11642632299878136913225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213922225711166510520690934657901418937521688631549386944537558614383382830019579317722143665700634703603515625 : Int) * (11642632299878136913225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2490617814726648463311545073607215600534649998456840857640520254543042984902380112851991071198182042841802924371121875870195556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082F02AtanP5 * (q11EdgeS003G034082F02AtanDown ^ 2)) = N3.frac (2490617814726648463311545073607215600534649998456840857640520254543042984902380112851991071198182042841802924371121875870195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2490617814726648463311545073607215600534649998456840857640520254543042984902380112851991071198182042841802924371121875870195556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2490617814726648463311545073607215600534649998456840857640520254543042984902380112851991071198182042841802924371121875870195556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082F02AtanP5 * (q11EdgeS003G034082F02AtanDown ^ 2)) = q11EdgeS003G034082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082F02AtanDown ^ 2) 5 q11EdgeS003G034082F02AtanP5 q11EdgeS003G034082F02AtanP6 q11EdgeS003G034082F02AtanP5_exact hBridge19
def q11EdgeS003G034082F02AtanSeries : QI := ⟨((3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785 : Rat) / (9009 * 2 ^ 520)), ((3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G034082F02AtanShifted : QI := ⟨((3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785 : Rat) / (9009 * 2 ^ 520)), ((3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G034082F02AtanPositive : QI := ⟨((4343797191840567296210695789211766252672187646268812951641517285610372725367400850854927680626384580844399054641737406596247168489365091283179419612374466335800045622454593057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4343797191843284915801472616096557219095277642060629805841453548292523973704847041127357046245327784345276939159265297365739930943844753351735516913878541674602640622930155999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G034082F02AtanValue : QI := ⟨((404888047663 : Rat) / 274877906944), ((809776095327 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_15a07b06cb6036b8 : q11EdgeS003G034082F02AtanSeries.lo = N3.frac (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff573bdd613a54d1 : q11EdgeS003G034082F02AtanSeries.hi = N3.frac (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanSeries_exact : atser q11EdgeS003G034082F02AtanRatio = q11EdgeS003G034082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082F02AtanRatio q11EdgeS003G034082F02AtanDown q11EdgeS003G034082F02AtanUp q11EdgeS003G034082F02AtanH0 q11EdgeS003G034082F02AtanP6 q11EdgeS003G034082F02AtanSeries
    q11EdgeS003G034082F02AtanDown_exact q11EdgeS003G034082F02AtanUp_exact q11EdgeS003G034082F02AtanH0_exact q11EdgeS003G034082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F02AtanDown = N3.frac (107901030115) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082F02AtanUp = N3.frac (26975257529) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G034082F02AtanH0 = N3.frac (1783787507054662580644770591788675757466690891029205773880177669190342675432223172426759433095034219508611249604679875495593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bdfd4d11cb172265
  have hBridge7 : q11EdgeS003G034082F02AtanP6 = N3.frac (2490617814726648463311545073607215600534649998456840857640520254543042984902380112851991071198182042841802924371121875870195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0c3c5be1e12e60aa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (107901030115 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107901030115 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G034082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (107901030115 : Int) * (1783787507054662580644770591788675757466690891029205773880177669190342675432223172426759433095034219508611249604679875495593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (192472509517465922065315007741856274622383849942338515551976931084857672688981983169420607222247614976154182945422345090784430842783195 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanH0) = N3.frac (192472509517465922065315007741856274622383849942338515551976931084857672688981983169420607222247614976154182945422345090784430842783195) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (107901030115 : Int) * (2490617814726648463311545073607215600534649998456840857640520254543042984902380112851991071198182042841802924371121875870195556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (268740227831775586332797497614472062194587079584476288908032203829716346677691206892019787111066149737925597523463488964605262588019266357421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanP6) = N3.frac (268740227831775586332797497614472062194587079584476288908032203829716346677691206892019787111066149737925597523463488964605262588019266357421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (268740227831775586332797497614472062194587079584476288908032203829716346677691206892019787111066149737925597523463488964605262588019266357421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (268740227831775586332797497614472062194587079584476288908032203829716346677691206892019787111066149737925597523463488964605262588019266357421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanP6) / (13 : Rat)) = N3.frac (268740227831775586332797497614472062194587079584476288908032203829716346677691206892019787111066149737925597523463488964605262588019266357421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((192472509517465922065315007741856274622383849942338515551976931084857672688981983169420607222247614976154182945422345090784430842783195 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (268740227831775586332797497614472062194587079584476288908032203829716346677691206892019787111066149737925597523463488964605262588019266357421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanH0) - ((q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanP6) / (13 : Rat))) = N3.frac (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((192472509517465922065315007741856274622383849942338515551976931084857672688981983169420607222247614976154182945422345090784430842783195 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (268740227831775586332797497614472062194587079584476288908032203829716346677691206892019787111066149737925597523463488964605262588019266357421875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3024904822182117293082608851167489193683348915614810428255653464086220356335013320315849435554131938827522448626726303235463557935098092960792350455520235019535 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanH0) + ((q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanP6) / (13 : Rat))) = N3.frac (3024904822182117293082608851167489193683348915614810428255653464086220356335013320315849435554131938827522448626726303235463557935098092960792350455520235019535) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26975257529 : Int) * 1099511627776 - (107901030115 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G034082F02AtanUp - q11EdgeS003G034082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3024904822182117293082608851167489193683348915614810428255653464086220356335013320315849435554131938827522448626726303235463557935098092960792350455520235019535 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanH0) + ((q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G034082F02AtanUp - q11EdgeS003G034082F02AtanDown)) = N3.frac (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G034082F02AtanSeries.lo = N3.frac (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15a07b06cb6036b8
  have hBridge52 : q11EdgeS003G034082F02AtanSeries.hi = N3.frac (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff573bdd613a54d1
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanH0) - ((q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanP6) / (13 : Rat))) = q11EdgeS003G034082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanH0) + ((q11EdgeS003G034082F02AtanDown * q11EdgeS003G034082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G034082F02AtanUp - q11EdgeS003G034082F02AtanDown)) = q11EdgeS003G034082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c4e4d3fc34b787b8 : q11EdgeS003G034082F02AtanShifted.lo = N3.frac (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76b08db677eef264 : q11EdgeS003G034082F02AtanShifted.hi = N3.frac (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanShifted_exact : atanS q11EdgeS003G034082F02AtanReduced = q11EdgeS003G034082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082F02AtanReduced q11EdgeS003G034082F02AtanRatio q11EdgeS003G034082F02AtanIndex q11EdgeS003G034082F02AtanSeries q11EdgeS003G034082F02AtanShifted
    q11EdgeS003G034082F02AtanIndex_exact q11EdgeS003G034082F02AtanRatio_exact q11EdgeS003G034082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F02AtanSeries.lo = N3.frac (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15a07b06cb6036b8
  have hBridge5 : q11EdgeS003G034082F02AtanSeries.hi = N3.frac (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff573bdd613a54d1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G034082F02AtanSeries.lo) = N3.frac (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G034082F02AtanSeries.hi) = N3.frac (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G034082F02AtanShifted.lo = N3.frac (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4e4d3fc34b787b8
  have hBridge17 : q11EdgeS003G034082F02AtanShifted.hi = N3.frac (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76b08db677eef264
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G034082F02AtanSeries.lo) = q11EdgeS003G034082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G034082F02AtanSeries.hi) = q11EdgeS003G034082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G034082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_69c1155e90c77262 : q11EdgeS003G034082F02AtanPositive.lo = N3.frac (4343797191840567296210695789211766252672187646268812951641517285610372725367400850854927680626384580844399054641737406596247168489365091283179419612374466335800045622454593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac9d800e3b6b5b9d : q11EdgeS003G034082F02AtanPositive.hi = N3.frac (4343797191843284915801472616096557219095277642060629805841453548292523973704847041127357046245327784345276939159265297365739930943844753351735516913878541674602640622930155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082F02AtanPositive_exact : atanP q11EdgeS003G034082F02AtanMagnitude = q11EdgeS003G034082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082F02AtanMagnitude q11EdgeS003G034082F02AtanReduced q11EdgeS003G034082F02AtanShifted q11EdgeS003G034082F02AtanPositive
    q11EdgeS003G034082F02AtanReduced_exact q11EdgeS003G034082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F02AtanMagnitude = N3.frac (6268659695702920162829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (1 : Int) * 615177522025000000000 < (6268659695702920162829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5653482173677920162828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082F02AtanShifted.lo = N3.frac (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4e4d3fc34b787b8
  have hBridge24 : q11EdgeS003G034082F02AtanShifted.hi = N3.frac (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76b08db677eef264
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3024904822210241125772405625180006003126555550863299548922922189184310501384278294310876704025795776510021447794905184057936310200763183773687058617844603215119 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4343797191840567296210695789211766252672187646268812951641517285610372725367400850854927680626384580844399054641737406596247168489365091283179419612374466335800045622454593057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082F02AtanShifted.hi) = N3.frac (4343797191840567296210695789211766252672187646268812951641517285610372725367400850854927680626384580844399054641737406596247168489365091283179419612374466335800045622454593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3024904822181744819126834010204831936351655257336608730563349379949793823700505333459354155541379599402586510943189538357296037539393150066845355752348848300785 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4343797191843284915801472616096557219095277642060629805841453548292523973704847041127357046245327784345276939159265297365739930943844753351735516913878541674602640622930155999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082F02AtanShifted.lo) = N3.frac (4343797191843284915801472616096557219095277642060629805841453548292523973704847041127357046245327784345276939159265297365739930943844753351735516913878541674602640622930155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082F02AtanPositive.lo = N3.frac (4343797191840567296210695789211766252672187646268812951641517285610372725367400850854927680626384580844399054641737406596247168489365091283179419612374466335800045622454593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69c1155e90c77262
  have hBridge46 : q11EdgeS003G034082F02AtanPositive.hi = N3.frac (4343797191843284915801472616096557219095277642060629805841453548292523973704847041127357046245327784345276939159265297365739930943844753351735516913878541674602640622930155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac9d800e3b6b5b9d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4343797191840567296210695789211766252672187646268812951641517285610372725367400850854927680626384580844399054641737406596247168489365091283179419612374466335800045622454593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4343797191840567296210695789211766252672187646268812951641517285610372725367400850854927680626384580844399054641737406596247168489365091283179419612374466335800045622454593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082F02AtanShifted.hi) = q11EdgeS003G034082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4343797191843284915801472616096557219095277642060629805841453548292523973704847041127357046245327784345276939159265297365739930943844753351735516913878541674602640622930155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4343797191843284915801472616096557219095277642060629805841453548292523973704847041127357046245327784345276939159265297365739930943844753351735516913878541674602640622930155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082F02AtanShifted.lo) = q11EdgeS003G034082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082F02AtanValue_exact : atanI q11EdgeS003G034082F02AtanArgument = q11EdgeS003G034082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082F02AtanArgument q11EdgeS003G034082F02AtanMagnitude q11EdgeS003G034082F02AtanPositive q11EdgeS003G034082F02AtanValue
    q11EdgeS003G034082F02AtanMagnitude_exact q11EdgeS003G034082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F02AtanArgument = N3.frac (6268659695702920162829) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (6268659695702920162829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6268659695702920162829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082F02AtanPositive.lo = N3.frac (4343797191840567296210695789211766252672187646268812951641517285610372725367400850854927680626384580844399054641737406596247168489365091283179419612374466335800045622454593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69c1155e90c77262
  have hBridge10 : q11EdgeS003G034082F02AtanPositive.hi = N3.frac (4343797191843284915801472616096557219095277642060629805841453548292523973704847041127357046245327784345276939159265297365739930943844753351735516913878541674602640622930155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac9d800e3b6b5b9d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1619552190652 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4343797191840567296210695789211766252672187646268812951641517285610372725367400850854927680626384580844399054641737406596247168489365091283179419612374466335800045622454593057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2459121615905245308253488328468603482976956671641601636019817696539688367729270627690604167255411996781915422386615712261167735148978648881361494423443748800112748749737951232 rfl
  have hInt13 : (4343797191840567296210695789211766252672187646268812951641517285610372725367400850854927680626384580844399054641737406596247168489365091283179419612374466335800045622454593057 : Int) * 1099511627776 < ((1619552190652 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 489875982748388902441394269403380593255016147638595432825679496978118569451700678803733858920995058395318391343903155711036091273209501720382176081825089599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G034082F02AtanPositive.lo) = N3.frac (1619552190652) 1099511627776 := root129_rdn_cert (1619552190652 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1619552190654 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4343797191843284915801472616096557219095277642060629805841453548292523973704847041127357046245327784345276939159265297365739930943844753351735516913878541674602640622930155999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2498178357182587021995280439948460991546523234204986904276363263957755831796928006863557563221269592471121192101009292464794252811308348226204752782754834105878453218101428223 rfl
  have hInt17 : (4343797191843284915801472616096557219095277642060629805841453548292523973704847041127357046245327784345276939159265297365739930943844753351735516913878541674602640622930155999 : Int) * 1099511627776 ≤ (1619552190654 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 450819241471047188699602157923523084685449585075210164569133929560051105384043299630780462955137462706112621629509575507409573610879802375538917722514004294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G034082F02AtanPositive.hi) = N3.frac (1619552190654) 1099511627776 := root129_rup_cert (1619552190654 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082F02AtanValue.lo = N3.frac (404888047663) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G034082F02AtanValue.hi = N3.frac (809776095327) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619552190652 : Int) * 274877906944 = (404888047663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082F02AtanPositive.lo) = q11EdgeS003G034082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619552190654 : Int) * 549755813888 = (809776095327 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082F02AtanPositive.hi) = q11EdgeS003G034082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082F02 : EV := ⟨⟨((944232917593 : Rat) / 274877906944), ((3776931670843 : Rat) / 1099511627776)⟩, ⟨((3456996784229 : Rat) / 2199023255552), ((3456996784425 : Rat) / 2199023255552)⟩, ⟨((404888047663 : Rat) / 274877906944), ((809776095327 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G034082F02AtU_exact : edge q11EdgeS003G034082F02U q11EdgeS003G034082Y = q11EdgeS003G034082F02 := by
  refine q11Edge082_exact q11EdgeS003G034082F02U q11EdgeS003G034082Y q11EdgeS003G034082F02LogArgument q11EdgeS003G034082F02AtanArgument q11EdgeS003G034082F02LogValue q11EdgeS003G034082F02AtanValue q11EdgeS003G034082F02
    q11EdgeS003G034082F02LogArgument_exact q11EdgeS003G034082F02AtanArgument_exact q11EdgeS003G034082F02LogValue_exact q11EdgeS003G034082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082F02U = N3.frac (6268659695702920162829) (1307732443485794605000) := rfl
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
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (6268659695702920162829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6268659695702920162829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082F02LogValue.lo = N3.frac (3456996784229) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G034082F02LogValue.hi = N3.frac (3456996784425) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3456996784229 : Int) * (2199023255552 : Int) = (3456996784229 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.lo) = N3.frac (3456996784229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3456996784425 : Int) * (2199023255552 : Int) = (3456996784425 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.hi) = N3.frac (3456996784425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082F02AtanValue.lo = N3.frac (404888047663) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G034082F02AtanValue.hi = N3.frac (809776095327) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3456996784229 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1257973528677 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.lo) - (1 : Rat)) = N3.frac (1257973528677) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6268659695702920162829 : Int) * (1257973528677 : Int) * (2875734055265103907352697896960000 : Int) = (7885807957478691531127208540947233 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.lo) - (1 : Rat))) = N3.frac (7885807957478691531127208540947233) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (404888047663 : Int) * (1123333615337931213809647616 : Int) = (778368830808951350867421875 : Int) * 261546488697158921 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082F02AtanValue.lo) = N3.frac (778368830808951350867421875) (1123333615337931213809647616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1123333615337931213809647616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7885807957478691531127208540947233 : Int) * 1123333615337931213809647616 + (778368830808951350867421875 : Int) * 2875734055265103907352697896960000) * (2875734055265103907352697896960000 : Int) = (9878432164349606989347808540947233 : Int) * 2875734055265103907352697896960000 * 1123333615337931213809647616 := rfl
  have hBridge57 : ((q11EdgeS003G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F02AtanValue.lo)) = N3.frac (9878432164349606989347808540947233) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3456996784425 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1257973528873 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.hi) - (1 : Rat)) = N3.frac (1257973528873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6268659695702920162829 : Int) * (1257973528873 : Int) * (2875734055265103907352697896960000 : Int) = (7885807958707348831484980892861717 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.hi) - (1 : Rat))) = N3.frac (7885807958707348831484980892861717) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (809776095327 : Int) * (2246667230675862427619295232 : Int) = (1556737661619825131491171875 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082F02AtanValue.hi) = N3.frac (1556737661619825131491171875) (2246667230675862427619295232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7885807958707348831484980892861717 : Int) * 2246667230675862427619295232 + (1556737661619825131491171875 : Int) * 2875734055265103907352697896960000) * (2875734055265103907352697896960000 : Int) = (9878432165580724999793680892861717 : Int) * 2875734055265103907352697896960000 * 2246667230675862427619295232 := rfl
  have hBridge77 : ((q11EdgeS003G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F02AtanValue.hi)) = N3.frac (9878432165580724999793680892861717) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2875734055265103907352697896960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3776931670372 : Int) * 2875734055265103907352697896960000 ≤ (9878432164349606989347808540947233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 756875123906460969463363884023808 rfl
  have hInt80 : (9878432164349606989347808540947233 : Int) * 1099511627776 < ((3776931670372 : Int)+1) * 2875734055265103907352697896960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2118858931358642937889334012936191 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F02AtanValue.lo))) = N3.frac (3776931670372) 1099511627776 := root129_rdn_cert (3776931670372 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2875734055265103907352697896960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3776931670843 : Int)-1) * 2875734055265103907352697896960000 < (9878432165580724999793680892861717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2790436798999305707503165103931391 rfl
  have hInt84 : (9878432165580724999793680892861717 : Int) * 1099511627776 ≤ (3776931670843 : Int) * 2875734055265103907352697896960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85297256265798199849532793028608 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F02AtanValue.hi))) = N3.frac (3776931670843) 1099511627776 := root129_rup_cert (3776931670843 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082F02.g.lo = N3.frac (944232917593) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3776931670372 : Int) * 274877906944 = (944232917593 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F02AtanValue.lo))) = q11EdgeS003G034082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082F02.g.hi = N3.frac (3776931670843) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3776931670843 : Int) * 1099511627776 = (3776931670843 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082F02AtanValue.hi))) = q11EdgeS003G034082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082F02.l.lo = N3.frac (3456996784229) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3456996784229 : Int) * 2199023255552 = (3456996784229 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.lo) = q11EdgeS003G034082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082F02.l.hi = N3.frac (3456996784425) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3456996784425 : Int) * 2199023255552 = (3456996784425 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082F02LogValue.hi) = q11EdgeS003G034082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082F02.a.lo = N3.frac (404888047663) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (404888047663 : Int) * 274877906944 = (404888047663 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G034082F02AtanValue.lo = q11EdgeS003G034082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082F02.a.hi = N3.frac (809776095327) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (809776095327 : Int) * 549755813888 = (809776095327 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G034082F02AtanValue.hi = q11EdgeS003G034082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082F02_exact : edge (q11EdgeS003G034082X + frequencyEdge 2) q11EdgeS003G034082Y = q11EdgeS003G034082F02 := by
  rw [q11EdgeS003G034082F02U_exact]
  exact q11EdgeS003G034082F02AtU_exact

end Li2Lean.P0.Q11Data
end
