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
def q11EdgeS003G034082P06U : Rat := ((1691596143502639045329 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082P06LogArgument : Rat := ((3239940896317820350152748141983248516718241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082P06AtanArgument : Rat := ((1691596143502639045329 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082P06U_exact : q11EdgeS003G034082X - pinnedEdge 6 = q11EdgeS003G034082P06U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 32 - (32 : Int) * 1307732443485794605000) * (1307732443485794605000 : Int) = (1691596143502639045329 : Int) * 1307732443485794605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G034082X - pinnedEdge 6) = N3.frac (1691596143502639045329) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082P06U = N3.frac (1691596143502639045329) (1307732443485794605000) := rfl
  have hInt9 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1691596143502639045329 : Int) * 1307732443485794605000 = (1691596143502639045329 : Int) * 1307732443485794605000 := rfl
  have hBridge12 : (q11EdgeS003G034082X - pinnedEdge 6) = q11EdgeS003G034082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082P06LogArgument_exact : q11EdgeS003G034082P06U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082P06LogArgument := by
  have hBridge1 : q11EdgeS003G034082P06U = N3.frac (1691596143502639045329) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1691596143502639045329 : Int) * (1691596143502639045329 : Int) * (1710164143745326980421736428247106025000000 : Int) = (2861497512713000990052123141983248516718241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082P06U * q11EdgeS003G034082P06U) = N3.frac (2861497512713000990052123141983248516718241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06U ^ 2) = (q11EdgeS003G034082P06U * q11EdgeS003G034082P06U) := pow_two q11EdgeS003G034082P06U
  have hBridge8 : (q11EdgeS003G034082P06U ^ 2) = N3.frac (2861497512713000990052123141983248516718241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2861497512713000990052123141983248516718241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (3239940896317820350152748141983248516718241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082P06U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (3239940896317820350152748141983248516718241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082P06LogArgument = N3.frac (3239940896317820350152748141983248516718241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3239940896317820350152748141983248516718241 : Int) * 1710164143745326980421736428247106025000000 = (3239940896317820350152748141983248516718241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082P06U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082P06AtanArgument_exact : q11EdgeS003G034082P06U / q11EdgeS003G034082Y = q11EdgeS003G034082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G034082P06U = N3.frac (1691596143502639045329) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1691596143502639045329 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (1691596143502639045329 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082P06U / q11EdgeS003G034082Y) = N3.frac (1691596143502639045329) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082P06AtanArgument = N3.frac (1691596143502639045329) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1691596143502639045329 : Int) * 615177522025000000000 = (1691596143502639045329 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082P06U / q11EdgeS003G034082Y) = q11EdgeS003G034082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082P06LogK : Int := 1
def q11EdgeS003G034082P06LogDown : Rat := ((1041523616851 : Rat) / 1099511627776)
def q11EdgeS003G034082P06LogUp : Rat := ((260380904213 : Rat) / 274877906944)
def q11EdgeS003G034082P06LogY : Rat := ((-57988010925 : Rat) / 2141035244627)
theorem q11EdgeS003G034082P06LogK_exact : logRed q11EdgeS003G034082P06LogArgument = q11EdgeS003G034082P06LogK := by
  have hBridge1 : q11EdgeS003G034082P06LogArgument = N3.frac (3239940896317820350152748141983248516718241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-62960125661596575612834493761846137884639 : Int) * 3239940896317820350152748141983248516718241 + (119279243875138231395232632291314046291845 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082P06LogArgument.num = (3239940896317820350152748141983248516718241 : Int) ∧ q11EdgeS003G034082P06LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (-62960125661596575612834493761846137884639) (119279243875138231395232632291314046291845) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3239940896317820350152748141983248516718241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3239940896317820350152748141983248516718241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3239940896317820350152748141983248516718241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1710164143745326980421736428247106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1710164143745326980421736428247106025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1710164143745326980421736428247106025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3420328287490653960843472856494212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3239940896317820350152748141983248516718241 : Int) * 1 * (3420328287490653960843472856494212050000000 : Int) = (3239940896317820350152748141983248516718241 : Int) * 1710164143745326980421736428247106025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082P06LogArgument / pow2z (1 : Int)) = N3.frac (3239940896317820350152748141983248516718241) (3420328287490653960843472856494212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3420328287490653960843472856494212050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3420328287490653960843472856494212049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3239940896317820350152748141983248516718241 : Int) * 3 ≤ (4 : Int) * 3420328287490653960843472856494212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3961490461009154792915647000027102649845277 rfl
  have hBridge42 : (q11EdgeS003G034082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3420328287490653960843472856494212050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3420328287490653960843472856494212049999999 rfl
  have hInt45 : (2 : Int) * 3420328287490653960843472856494212050000000 ≤ (3239940896317820350152748141983248516718241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2879166113972153128771298712961321450154723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G034082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G034082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3239940896317820350152748141983248516718241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G034082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G034082P06LogDown_exact : rdn (q11EdgeS003G034082P06LogArgument / pow2z q11EdgeS003G034082P06LogK) = q11EdgeS003G034082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P06LogArgument = N3.frac (3239940896317820350152748141983248516718241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420328287490653960843472856494212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3239940896317820350152748141983248516718241 : Int) * 1 * (3420328287490653960843472856494212050000000 : Int) = (3239940896317820350152748141983248516718241 : Int) * 1710164143745326980421736428247106025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P06LogArgument / pow2z q11EdgeS003G034082P06LogK) = N3.frac (3239940896317820350152748141983248516718241) (3420328287490653960843472856494212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3420328287490653960843472856494212050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1041523616851 : Int) * 3420328287490653960843472856494212050000000 ≤ (3239940896317820350152748141983248516718241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3386245675823619660264923277863456911462016 rfl
  have hInt18 : (3239940896317820350152748141983248516718241 : Int) * 1099511627776 < ((1041523616851 : Int)+1) * 3420328287490653960843472856494212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34082611667034300578549578630755138537983 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082P06LogArgument / pow2z q11EdgeS003G034082P06LogK)) = N3.frac (1041523616851) 1099511627776 := root129_rdn_cert (1041523616851 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P06LogDown = N3.frac (1041523616851) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041523616851 : Int) * 1099511627776 = (1041523616851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082P06LogArgument / pow2z q11EdgeS003G034082P06LogK)) = q11EdgeS003G034082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P06LogUp_exact : rup (q11EdgeS003G034082P06LogArgument / pow2z q11EdgeS003G034082P06LogK) = q11EdgeS003G034082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P06LogArgument = N3.frac (3239940896317820350152748141983248516718241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420328287490653960843472856494212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3239940896317820350152748141983248516718241 : Int) * 1 * (3420328287490653960843472856494212050000000 : Int) = (3239940896317820350152748141983248516718241 : Int) * 1710164143745326980421736428247106025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P06LogArgument / pow2z q11EdgeS003G034082P06LogK) = N3.frac (3239940896317820350152748141983248516718241) (3420328287490653960843472856494212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3420328287490653960843472856494212050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1041523616852 : Int)-1) * 3420328287490653960843472856494212050000000 < (3239940896317820350152748141983248516718241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3386245675823619660264923277863456911462015 rfl
  have hInt18 : (3239940896317820350152748141983248516718241 : Int) * 1099511627776 ≤ (1041523616852 : Int) * 3420328287490653960843472856494212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34082611667034300578549578630755138537984 rfl
  have hBridge19 : (rup (q11EdgeS003G034082P06LogArgument / pow2z q11EdgeS003G034082P06LogK)) = N3.frac (1041523616852) 1099511627776 := root129_rup_cert (1041523616852 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P06LogUp = N3.frac (260380904213) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041523616852 : Int) * 274877906944 = (260380904213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082P06LogArgument / pow2z q11EdgeS003G034082P06LogK)) = q11EdgeS003G034082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P06LogY_exact : logCoordinate q11EdgeS003G034082P06LogDown = q11EdgeS003G034082P06LogY := by
  have hBridge1 : q11EdgeS003G034082P06LogDown = N3.frac (1041523616851) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1041523616851 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-57988010925 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082P06LogDown - (1 : Rat)) = N3.frac (-57988010925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1041523616851 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2141035244627 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082P06LogDown + (1 : Rat)) = N3.frac (2141035244627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57988010925 : Int) * 1099511627776 * (2141035244627 : Int) = (-57988010925 : Int) * 1099511627776 * (2141035244627 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082P06LogDown - (1 : Rat)) / (q11EdgeS003G034082P06LogDown + (1 : Rat))) = N3.frac (-57988010925) (2141035244627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082P06LogDown = ((q11EdgeS003G034082P06LogDown - (1 : Rat)) / (q11EdgeS003G034082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082P06LogDown = N3.frac (-57988010925) (2141035244627) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt23 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57988010925 : Int) * 2141035244627 = (-57988010925 : Int) * 2141035244627 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082P06LogDown = q11EdgeS003G034082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082P06LogH0 : Rat := ((155896051574656305593943142195752722966977940652142649311729541400069995950809082013416800460449721373972063349004859778836348 : Rat) / 155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973)
def q11EdgeS003G034082P06LogH1 : Rat := ((34015155510029168481470625774764555123619474390459359036069021442405213021734844105560683075949501837 : Rat) / 102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511)
def q11EdgeS003G034082P06LogH2 : Rat := ((7420979786549225270447581103803499801768596167462825480064676910800713240928 : Rat) / 37085456426675779146533847279652776026080985874264179245325186833021192470265)
def q11EdgeS003G034082P06LogH3 : Rat := ((231278792077679784200489648313467973936586638672551 : Rat) / 1618027844662557393774604268781608645042067640835357)
def q11EdgeS003G034082P06LogH4 : Rat := ((50454614590784316330261044 : Rat) / 453819159954764775504543771)
def q11EdgeS003G034082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P06LogP1 : Rat := ((3362609411037919355625 : Rat) / 4584031918734997732369129)
def q11EdgeS003G034082P06LogP2 : Rat := ((11307142051200782885168799451281015219140625 : Rat) / 21013348631981264854215639854306605779767112218641)
def q11EdgeS003G034082P06LogP3 : Rat := ((38021502273310355920778211802950307026063922635327505666259765625 : Rat) / 96325860848508517263724278648448768898911651621465400637208277488366733689)
def q11EdgeS003G034082P06LogP4 : Rat := ((127851461366033047809066786784507293311289613657452445646912383936982403491363525390625 : Rat) / 441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881)
def q11EdgeS003G034082P06LogP5 : Rat := ((429914527204373687330495463804489284074137589726580698704919361536953514791181221048009331307315826416015625 : Rat) / 2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649)
def q11EdgeS003G034082P06LogP6 : Rat := ((1445634635119344563223711896787063145075799225557766046446139917129724127313421360608967958604538332087897096734106540679931640625 : Rat) / 9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721)
theorem q11EdgeS003G034082P06LogH6_exact : hsum (q11EdgeS003G034082P06LogY ^ 2) 6 0 = q11EdgeS003G034082P06LogH6 := by
  have hBridge1 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt2 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge6 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge8 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082P06LogH5_exact : hsum (q11EdgeS003G034082P06LogY ^ 2) 5 1 = q11EdgeS003G034082P06LogH5 := by
  have hBridge1 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt2 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge6 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge8 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3362609411037919355625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4584031918734997732369129 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH6)) = q11EdgeS003G034082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 5 0 q11EdgeS003G034082P06LogH6 q11EdgeS003G034082P06LogH5 q11EdgeS003G034082P06LogH6_exact hBridge32
theorem q11EdgeS003G034082P06LogH4_exact : hsum (q11EdgeS003G034082P06LogY ^ 2) 4 2 = q11EdgeS003G034082P06LogH4 := by
  have hBridge1 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt2 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge6 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge8 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P06LogH4 = N3.frac (50454614590784316330261044) (453819159954764775504543771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50424351106084975056060419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3362609411037919355625 : Int) * (1 : Int) * (50424351106084975056060419 : Int) = (3362609411037919355625 : Int) * 4584031918734997732369129 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH5) = N3.frac (3362609411037919355625) (50424351106084975056060419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50424351106084975056060419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453819159954764775504543771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50424351106084975056060419 + (3362609411037919355625 : Int) * 9) * (453819159954764775504543771 : Int) = (50454614590784316330261044 : Int) * 9 * 50424351106084975056060419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH5)) = N3.frac (50454614590784316330261044) (453819159954764775504543771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453819159954764775504543771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453819159954764775504543771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50454614590784316330261044 : Int) * 453819159954764775504543771 = (50454614590784316330261044 : Int) * 453819159954764775504543771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH5)) = q11EdgeS003G034082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 4 1 q11EdgeS003G034082P06LogH5 q11EdgeS003G034082P06LogH4 q11EdgeS003G034082P06LogH5_exact hBridge32
theorem q11EdgeS003G034082P06LogH3_exact : hsum (q11EdgeS003G034082P06LogY ^ 2) 3 3 = q11EdgeS003G034082P06LogH3 := by
  have hBridge1 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt2 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge6 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge8 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P06LogH3 = N3.frac (231278792077679784200489648313467973936586638672551) (1618027844662557393774604268781608645042067640835357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P06LogH4 = N3.frac (50454614590784316330261044) (453819159954764775504543771) := rfl
  have hInt19 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (453819159954764775504543771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231146834951793913396372038397372663577438234405051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3362609411037919355625 : Int) * (50454614590784316330261044 : Int) * (231146834951793913396372038397372663577438234405051 : Int) = (18851017983695829159658559442187194164057752500 : Int) * 4584031918734997732369129 * 453819159954764775504543771 := rfl
  have hBridge23 : ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH4) = N3.frac (18851017983695829159658559442187194164057752500) (231146834951793913396372038397372663577438234405051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231146834951793913396372038397372663577438234405051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1618027844662557393774604268781608645042067640835357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231146834951793913396372038397372663577438234405051 + (18851017983695829159658559442187194164057752500 : Int) * 7) * (1618027844662557393774604268781608645042067640835357 : Int) = (231278792077679784200489648313467973936586638672551 : Int) * 7 * 231146834951793913396372038397372663577438234405051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH4)) = N3.frac (231278792077679784200489648313467973936586638672551) (1618027844662557393774604268781608645042067640835357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1618027844662557393774604268781608645042067640835357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1618027844662557393774604268781608645042067640835357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231278792077679784200489648313467973936586638672551 : Int) * 1618027844662557393774604268781608645042067640835357 = (231278792077679784200489648313467973936586638672551 : Int) * 1618027844662557393774604268781608645042067640835357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH4)) = q11EdgeS003G034082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 3 2 q11EdgeS003G034082P06LogH4 q11EdgeS003G034082P06LogH3 q11EdgeS003G034082P06LogH4_exact hBridge32
theorem q11EdgeS003G034082P06LogH2_exact : hsum (q11EdgeS003G034082P06LogY ^ 2) 2 4 = q11EdgeS003G034082P06LogH2 := by
  have hBridge1 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt2 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge6 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge8 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P06LogH2 = N3.frac (7420979786549225270447581103803499801768596167462825480064676910800713240928) (37085456426675779146533847279652776026080985874264179245325186833021192470265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P06LogH3 = N3.frac (231278792077679784200489648313467973936586638672551) (1618027844662557393774604268781608645042067640835357) := rfl
  have hInt19 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1618027844662557393774604268781608645042067640835357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7417091285335155829306769455930555205216197174852835849065037366604238494053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3362609411037919355625 : Int) * (231278792077679784200489648313467973936586638672551 : Int) * (7417091285335155829306769455930555205216197174852835849065037366604238494053 : Int) = (777700242813888228162329574588919310479798521997926199927908839294949375 : Int) * 4584031918734997732369129 * 1618027844662557393774604268781608645042067640835357 := rfl
  have hBridge23 : ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH3) = N3.frac (777700242813888228162329574588919310479798521997926199927908839294949375) (7417091285335155829306769455930555205216197174852835849065037366604238494053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7417091285335155829306769455930555205216197174852835849065037366604238494053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37085456426675779146533847279652776026080985874264179245325186833021192470265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7417091285335155829306769455930555205216197174852835849065037366604238494053 + (777700242813888228162329574588919310479798521997926199927908839294949375 : Int) * 5) * (37085456426675779146533847279652776026080985874264179245325186833021192470265 : Int) = (7420979786549225270447581103803499801768596167462825480064676910800713240928 : Int) * 5 * 7417091285335155829306769455930555205216197174852835849065037366604238494053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH3)) = N3.frac (7420979786549225270447581103803499801768596167462825480064676910800713240928) (37085456426675779146533847279652776026080985874264179245325186833021192470265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37085456426675779146533847279652776026080985874264179245325186833021192470265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37085456426675779146533847279652776026080985874264179245325186833021192470265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7420979786549225270447581103803499801768596167462825480064676910800713240928 : Int) * 37085456426675779146533847279652776026080985874264179245325186833021192470265 = (7420979786549225270447581103803499801768596167462825480064676910800713240928 : Int) * 37085456426675779146533847279652776026080985874264179245325186833021192470265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH3)) = q11EdgeS003G034082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 2 3 q11EdgeS003G034082P06LogH3 q11EdgeS003G034082P06LogH2 q11EdgeS003G034082P06LogH3_exact hBridge32
theorem q11EdgeS003G034082P06LogH1_exact : hsum (q11EdgeS003G034082P06LogY ^ 2) 1 5 = q11EdgeS003G034082P06LogH1 := by
  have hBridge1 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt2 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge6 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge8 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P06LogH1 = N3.frac (34015155510029168481470625774764555123619474390459359036069021442405213021734844105560683075949501837) (102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P06LogH2 = N3.frac (7420979786549225270447581103803499801768596167462825480064676910800713240928) (37085456426675779146533847279652776026080985874264179245325186833021192470265) := rfl
  have hInt19 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37085456426675779146533847279652776026080985874264179245325186833021192470265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34000183196147544924542158882924694870644098467939715890456653176163845759902101196467306438867289837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3362609411037919355625 : Int) * (7420979786549225270447581103803499801768596167462825480064676910800713240928 : Int) * (34000183196147544924542158882924694870644098467939715890456653176163845759902101196467306438867289837 : Int) = (4990771293874518976155630613286750991791974173214381870789422080455753944247636364458879027404000 : Int) * 4584031918734997732369129 * 37085456426675779146533847279652776026080985874264179245325186833021192470265 := rfl
  have hBridge23 : ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH2) = N3.frac (4990771293874518976155630613286750991791974173214381870789422080455753944247636364458879027404000) (34000183196147544924542158882924694870644098467939715890456653176163845759902101196467306438867289837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34000183196147544924542158882924694870644098467939715890456653176163845759902101196467306438867289837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34000183196147544924542158882924694870644098467939715890456653176163845759902101196467306438867289837 + (4990771293874518976155630613286750991791974173214381870789422080455753944247636364458879027404000 : Int) * 3) * (102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511 : Int) = (34015155510029168481470625774764555123619474390459359036069021442405213021734844105560683075949501837 : Int) * 3 * 34000183196147544924542158882924694870644098467939715890456653176163845759902101196467306438867289837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH2)) = N3.frac (34015155510029168481470625774764555123619474390459359036069021442405213021734844105560683075949501837) (102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34015155510029168481470625774764555123619474390459359036069021442405213021734844105560683075949501837 : Int) * 102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511 = (34015155510029168481470625774764555123619474390459359036069021442405213021734844105560683075949501837 : Int) * 102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH2)) = q11EdgeS003G034082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 1 4 q11EdgeS003G034082P06LogH2 q11EdgeS003G034082P06LogH1 q11EdgeS003G034082P06LogH2_exact hBridge32
theorem q11EdgeS003G034082P06LogH0_exact : hsum (q11EdgeS003G034082P06LogY ^ 2) 0 6 = q11EdgeS003G034082P06LogH0 := by
  have hBridge1 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt2 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge6 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge8 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P06LogH0 = N3.frac (155896051574656305593943142195752722966977940652142649311729541400069995950809082013416800460449721373972063349004859778836348) (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P06LogH1 = N3.frac (34015155510029168481470625774764555123619474390459359036069021442405213021734844105560683075949501837) (102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511) := rfl
  have hInt19 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3362609411037919355625 : Int) * (34015155510029168481470625774764555123619474390459359036069021442405213021734844105560683075949501837 : Int) * (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 : Int) = (38126560678647473199574059881351461749885233761536523998100329496730274069488549354633758250289637739810945350566264594375 : Int) * 4584031918734997732369129 * 102000549588442634773626476648774084611932295403819147671369959528491537279706303589401919316601869511 := rfl
  have hBridge23 : ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH1) = N3.frac (38126560678647473199574059881351461749885233761536523998100329496730274069488549354633758250289637739810945350566264594375) (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 + (38126560678647473199574059881351461749885233761536523998100329496730274069488549354633758250289637739810945350566264594375 : Int) * 1) * (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 : Int) = (155896051574656305593943142195752722966977940652142649311729541400069995950809082013416800460449721373972063349004859778836348 : Int) * 1 * 155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH1)) = N3.frac (155896051574656305593943142195752722966977940652142649311729541400069995950809082013416800460449721373972063349004859778836348) (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155896051574656305593943142195752722966977940652142649311729541400069995950809082013416800460449721373972063349004859778836348 : Int) * 155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 = (155896051574656305593943142195752722966977940652142649311729541400069995950809082013416800460449721373972063349004859778836348 : Int) * 155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P06LogY ^ 2) * q11EdgeS003G034082P06LogH1)) = q11EdgeS003G034082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 0 5 q11EdgeS003G034082P06LogH1 q11EdgeS003G034082P06LogH0 q11EdgeS003G034082P06LogH1_exact hBridge32
theorem q11EdgeS003G034082P06LogP0_exact : (q11EdgeS003G034082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P06LogP0 := by
  have hBridge1 : q11EdgeS003G034082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082P06LogP1_exact : (q11EdgeS003G034082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P06LogP1 := by
  have hBridge1 : q11EdgeS003G034082P06LogP1 = N3.frac (3362609411037919355625) (4584031918734997732369129) := rfl
  have hBridge2 : q11EdgeS003G034082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt4 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge8 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge10 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3362609411037919355625 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 1 * 4584031918734997732369129 := rfl
  have hBridge15 : (q11EdgeS003G034082P06LogP0 * (q11EdgeS003G034082P06LogY ^ 2)) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3362609411037919355625 : Int) * 4584031918734997732369129 = (3362609411037919355625 : Int) * 4584031918734997732369129 := rfl
  have hBridge19 : (q11EdgeS003G034082P06LogP0 * (q11EdgeS003G034082P06LogY ^ 2)) = q11EdgeS003G034082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 0 q11EdgeS003G034082P06LogP0 q11EdgeS003G034082P06LogP1 q11EdgeS003G034082P06LogP0_exact hBridge19
theorem q11EdgeS003G034082P06LogP2_exact : (q11EdgeS003G034082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P06LogP2 := by
  have hBridge1 : q11EdgeS003G034082P06LogP2 = N3.frac (11307142051200782885168799451281015219140625) (21013348631981264854215639854306605779767112218641) := rfl
  have hBridge2 : q11EdgeS003G034082P06LogP1 = N3.frac (3362609411037919355625) (4584031918734997732369129) := rfl
  have hBridge3 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt4 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge8 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge10 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge9.trans hBridge8
  have hInt11 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21013348631981264854215639854306605779767112218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3362609411037919355625 : Int) * (3362609411037919355625 : Int) * (21013348631981264854215639854306605779767112218641 : Int) = (11307142051200782885168799451281015219140625 : Int) * 4584031918734997732369129 * 4584031918734997732369129 := rfl
  have hBridge15 : (q11EdgeS003G034082P06LogP1 * (q11EdgeS003G034082P06LogY ^ 2)) = N3.frac (11307142051200782885168799451281015219140625) (21013348631981264854215639854306605779767112218641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21013348631981264854215639854306605779767112218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21013348631981264854215639854306605779767112218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11307142051200782885168799451281015219140625 : Int) * 21013348631981264854215639854306605779767112218641 = (11307142051200782885168799451281015219140625 : Int) * 21013348631981264854215639854306605779767112218641 := rfl
  have hBridge19 : (q11EdgeS003G034082P06LogP1 * (q11EdgeS003G034082P06LogY ^ 2)) = q11EdgeS003G034082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 1 q11EdgeS003G034082P06LogP1 q11EdgeS003G034082P06LogP2 q11EdgeS003G034082P06LogP1_exact hBridge19
theorem q11EdgeS003G034082P06LogP3_exact : (q11EdgeS003G034082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P06LogP3 := by
  have hBridge1 : q11EdgeS003G034082P06LogP3 = N3.frac (38021502273310355920778211802950307026063922635327505666259765625) (96325860848508517263724278648448768898911651621465400637208277488366733689) := rfl
  have hBridge2 : q11EdgeS003G034082P06LogP2 = N3.frac (11307142051200782885168799451281015219140625) (21013348631981264854215639854306605779767112218641) := rfl
  have hBridge3 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt4 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge8 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge10 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge9.trans hBridge8
  have hInt11 : (21013348631981264854215639854306605779767112218641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96325860848508517263724278648448768898911651621465400637208277488366733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11307142051200782885168799451281015219140625 : Int) * (3362609411037919355625 : Int) * (96325860848508517263724278648448768898911651621465400637208277488366733689 : Int) = (38021502273310355920778211802950307026063922635327505666259765625 : Int) * 21013348631981264854215639854306605779767112218641 * 4584031918734997732369129 := rfl
  have hBridge15 : (q11EdgeS003G034082P06LogP2 * (q11EdgeS003G034082P06LogY ^ 2)) = N3.frac (38021502273310355920778211802950307026063922635327505666259765625) (96325860848508517263724278648448768898911651621465400637208277488366733689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96325860848508517263724278648448768898911651621465400637208277488366733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96325860848508517263724278648448768898911651621465400637208277488366733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38021502273310355920778211802950307026063922635327505666259765625 : Int) * 96325860848508517263724278648448768898911651621465400637208277488366733689 = (38021502273310355920778211802950307026063922635327505666259765625 : Int) * 96325860848508517263724278648448768898911651621465400637208277488366733689 := rfl
  have hBridge19 : (q11EdgeS003G034082P06LogP2 * (q11EdgeS003G034082P06LogY ^ 2)) = q11EdgeS003G034082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 2 q11EdgeS003G034082P06LogP2 q11EdgeS003G034082P06LogP3 q11EdgeS003G034082P06LogP2_exact hBridge19
theorem q11EdgeS003G034082P06LogP4_exact : (q11EdgeS003G034082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P06LogP4 := by
  have hBridge1 : q11EdgeS003G034082P06LogP4 = N3.frac (127851461366033047809066786784507293311289613657452445646912383936982403491363525390625) (441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881) := rfl
  have hBridge2 : q11EdgeS003G034082P06LogP3 = N3.frac (38021502273310355920778211802950307026063922635327505666259765625) (96325860848508517263724278648448768898911651621465400637208277488366733689) := rfl
  have hBridge3 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt4 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge8 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge10 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge9.trans hBridge8
  have hInt11 : (96325860848508517263724278648448768898911651621465400637208277488366733689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38021502273310355920778211802950307026063922635327505666259765625 : Int) * (3362609411037919355625 : Int) * (441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881 : Int) = (127851461366033047809066786784507293311289613657452445646912383936982403491363525390625 : Int) * 96325860848508517263724278648448768898911651621465400637208277488366733689 * 4584031918734997732369129 := rfl
  have hBridge15 : (q11EdgeS003G034082P06LogP3 * (q11EdgeS003G034082P06LogY ^ 2)) = N3.frac (127851461366033047809066786784507293311289613657452445646912383936982403491363525390625) (441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127851461366033047809066786784507293311289613657452445646912383936982403491363525390625 : Int) * 441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881 = (127851461366033047809066786784507293311289613657452445646912383936982403491363525390625 : Int) * 441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881 := rfl
  have hBridge19 : (q11EdgeS003G034082P06LogP3 * (q11EdgeS003G034082P06LogY ^ 2)) = q11EdgeS003G034082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 3 q11EdgeS003G034082P06LogP3 q11EdgeS003G034082P06LogP4 q11EdgeS003G034082P06LogP3_exact hBridge19
theorem q11EdgeS003G034082P06LogP5_exact : (q11EdgeS003G034082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P06LogP5 := by
  have hBridge1 : q11EdgeS003G034082P06LogP5 = N3.frac (429914527204373687330495463804489284074137589726580698704919361536953514791181221048009331307315826416015625) (2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649) := rfl
  have hBridge2 : q11EdgeS003G034082P06LogP4 = N3.frac (127851461366033047809066786784507293311289613657452445646912383936982403491363525390625) (441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881) := rfl
  have hBridge3 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt4 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge8 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge10 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge9.trans hBridge8
  have hInt11 : (441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127851461366033047809066786784507293311289613657452445646912383936982403491363525390625 : Int) * (3362609411037919355625 : Int) * (2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649 : Int) = (429914527204373687330495463804489284074137589726580698704919361536953514791181221048009331307315826416015625 : Int) * 441560820729188895123924141336684348969403876207009297278657833456673321557170145408666317387886881 * 4584031918734997732369129 := rfl
  have hBridge15 : (q11EdgeS003G034082P06LogP4 * (q11EdgeS003G034082P06LogY ^ 2)) = N3.frac (429914527204373687330495463804489284074137589726580698704919361536953514791181221048009331307315826416015625) (2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (429914527204373687330495463804489284074137589726580698704919361536953514791181221048009331307315826416015625 : Int) * 2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649 = (429914527204373687330495463804489284074137589726580698704919361536953514791181221048009331307315826416015625 : Int) * 2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649 := rfl
  have hBridge19 : (q11EdgeS003G034082P06LogP4 * (q11EdgeS003G034082P06LogY ^ 2)) = q11EdgeS003G034082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 4 q11EdgeS003G034082P06LogP4 q11EdgeS003G034082P06LogP5 q11EdgeS003G034082P06LogP4_exact hBridge19
theorem q11EdgeS003G034082P06LogP6_exact : (q11EdgeS003G034082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P06LogP6 := by
  have hBridge1 : q11EdgeS003G034082P06LogP6 = N3.frac (1445634635119344563223711896787063145075799225557766046446139917129724127313421360608967958604538332087897096734106540679931640625) (9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721) := rfl
  have hBridge2 : q11EdgeS003G034082P06LogP5 = N3.frac (429914527204373687330495463804489284074137589726580698704919361536953514791181221048009331307315826416015625) (2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649) := rfl
  have hBridge3 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hInt4 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge8 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge10 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge9.trans hBridge8
  have hInt11 : (2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (429914527204373687330495463804489284074137589726580698704919361536953514791181221048009331307315826416015625 : Int) * (3362609411037919355625 : Int) * (9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721 : Int) = (1445634635119344563223711896787063145075799225557766046446139917129724127313421360608967958604538332087897096734106540679931640625 : Int) * 2024128896285424131438228157608719110457507213225728737503005728189263190607007707325482684444148464106912368878627188496649 * 4584031918734997732369129 := rfl
  have hBridge15 : (q11EdgeS003G034082P06LogP5 * (q11EdgeS003G034082P06LogY ^ 2)) = N3.frac (1445634635119344563223711896787063145075799225557766046446139917129724127313421360608967958604538332087897096734106540679931640625) (9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1445634635119344563223711896787063145075799225557766046446139917129724127313421360608967958604538332087897096734106540679931640625 : Int) * 9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721 = (1445634635119344563223711896787063145075799225557766046446139917129724127313421360608967958604538332087897096734106540679931640625 : Int) * 9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721 := rfl
  have hBridge19 : (q11EdgeS003G034082P06LogP5 * (q11EdgeS003G034082P06LogY ^ 2)) = q11EdgeS003G034082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06LogY ^ 2) 5 q11EdgeS003G034082P06LogP5 q11EdgeS003G034082P06LogP6 q11EdgeS003G034082P06LogP5_exact hBridge19
def q11EdgeS003G034082P06LogPositive : QI := ⟨((351275125689 : Rat) / 549755813888), ((175637562845 : Rat) / 274877906944)⟩
theorem q11EdgeS003G034082P06LogPositive_exact : logPos q11EdgeS003G034082P06LogArgument q11EdgeS003G034082P06LogK = q11EdgeS003G034082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082P06LogArgument q11EdgeS003G034082P06LogK q11EdgeS003G034082P06LogDown q11EdgeS003G034082P06LogUp q11EdgeS003G034082P06LogY q11EdgeS003G034082P06LogH0 q11EdgeS003G034082P06LogP6 q11EdgeS003G034082P06LogPositive
    q11EdgeS003G034082P06LogDown_exact q11EdgeS003G034082P06LogUp_exact q11EdgeS003G034082P06LogY_exact q11EdgeS003G034082P06LogH0_exact q11EdgeS003G034082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P06LogDown = N3.frac (1041523616851) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082P06LogUp = N3.frac (260380904213) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G034082P06LogY = N3.frac (-57988010925) (2141035244627) := rfl
  have hBridge7 : q11EdgeS003G034082P06LogH0 = N3.frac (155896051574656305593943142195752722966977940652142649311729541400069995950809082013416800460449721373972063349004859778836348) (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973) := rfl
  have hBridge8 : q11EdgeS003G034082P06LogP6 = N3.frac (1445634635119344563223711896787063145075799225557766046446139917129724127313421360608967958604538332087897096734106540679931640625) (9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1041523616851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1041523616850 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2141035244627 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2141035244626 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57988010925 : Int) * 1 < (0 : Int) * 2141035244627 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57988010924 rfl
  have hBridge16 : q11EdgeS003G034082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G034082P06LogY) = N3.frac (57988010925) (2141035244627) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57988010925) (2141035244627))
  have hInt18 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57988010925 : Int) * (155896051574656305593943142195752722966977940652142649311729541400069995950809082013416800460449721373972063349004859778836348 : Int) * (333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071 : Int) = (-9040101941875533301901713543476137388007615236770449572947016377352498720960222810383234421679103473447098020126885896733255231611101900 : Int) * 2141035244627 * 155857925013977658120743568135871371505228055418381112787731441070573265676739593464062166702199431736232252403654293514241973 := rfl
  have hBridge22 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogH0) = N3.frac (-9040101941875533301901713543476137388007615236770449572947016377352498720960222810383234421679103473447098020126885896733255231611101900) (333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9040101941875533301901713543476137388007615236770449572947016377352498720960222810383234421679103473447098020126885896733255231611101900 : Int) * (333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071 : Int) = (-18080203883751066603803427086952274776015230473540899145894032754704997441920445620766468843358206946894196040253771793466510463222203800 : Int) * 1 * 333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogH0)) = N3.frac (-18080203883751066603803427086952274776015230473540899145894032754704997441920445620766468843358206946894196040253771793466510463222203800) (333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19865962636744482348512076150201078890292420742645915895602010238501790397257849325172906923008978370764153576328494560313710711894535766483642663361148135972067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57988010925 : Int) * (1445634635119344563223711896787063145075799225557766046446139917129724127313421360608967958604538332087897096734106540679931640625 : Int) * (19865962636744482348512076150201078890292420742645915895602010238501790397257849325172906923008978370764153576328494560313710711894535766483642663361148135972067 : Int) = (83829477014858941211055958689940690055320305444750276719912818938597037336886768758121198636534916555694254905693151901061832904815673828125 : Int) * 2141035244627 * 9278671468206226005472879756466812875588389459343246432142242085179147387192905038140023940724622354665832562984664975147100274673154280062647548721 := rfl
  have hBridge32 : ((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) = N3.frac (83829477014858941211055958689940690055320305444750276719912818938597037336886768758121198636534916555694254905693151901061832904815673828125) (19865962636744482348512076150201078890292420742645915895602010238501790397257849325172906923008978370764153576328494560313710711894535766483642663361148135972067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2141035244627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57988010925 : Int) * (-57988010925 : Int) * (4584031918734997732369129 : Int) = (3362609411037919355625 : Int) * 2141035244627 * 2141035244627 := rfl
  have hBridge37 : (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) = N3.frac (3362609411037919355625) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G034082P06LogY ^ 2) = (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogY) := pow_two q11EdgeS003G034082P06LogY
  have hBridge39 : (q11EdgeS003G034082P06LogY ^ 2) = N3.frac (3362609411037919355625) (4584031918734997732369129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4584031918734997732369129 - (3362609411037919355625 : Int) * 1) * (4584031918734997732369129 : Int) = (4580669309323959813013504 : Int) * 1 * 4584031918734997732369129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2)) = N3.frac (4580669309323959813013504) (4584031918734997732369129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19865962636744482348512076150201078890292420742645915895602010238501790397257849325172906923008978370764153576328494560313710711894535766483642663361148135972067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4584031918734997732369129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19851389991067948947523960490149123751362520928759333567092635922853538330080813342263469746788797056665467503848397303291591714463066064425966049213581929480192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4580669309323959813013504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (83829477014858941211055958689940690055320305444750276719912818938597037336886768758121198636534916555694254905693151901061832904815673828125 : Int) * 4584031918734997732369129 * (19851389991067948947523960490149123751362520928759333567092635922853538330080813342263469746788797056665467503848397303291591714463066064425966049213581929480192 : Int) = (83829477014858941211055958689940690055320305444750276719912818938597037336886768758121198636534916555694254905693151901061832904815673828125 : Int) * 19865962636744482348512076150201078890292420742645915895602010238501790397257849325172906923008978370764153576328494560313710711894535766483642663361148135972067 * (4580669309323959813013504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) / ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2))) = N3.frac (83829477014858941211055958689940690055320305444750276719912818938597037336886768758121198636534916555694254905693151901061832904815673828125) (19851389991067948947523960490149123751362520928759333567092635922853538330080813342263469746788797056665467503848397303291591714463066064425966049213581929480192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19851389991067948947523960490149123751362520928759333567092635922853538330080813342263469746788797056665467503848397303291591714463066064425966049213581929480192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9925694995533974473761980245074561875681260464379666783546317961426769165040406671131734873394398528332733751924198651645795857231533032212983024606790964740096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (83829477014858941211055958689940690055320305444750276719912818938597037336886768758121198636534916555694254905693151901061832904815673828125 : Int) * (9925694995533974473761980245074561875681260464379666783546317961426769165040406671131734873394398528332733751924198651645795857231533032212983024606790964740096 : Int) = (83829477014858941211055958689940690055320305444750276719912818938597037336886768758121198636534916555694254905693151901061832904815673828125 : Int) * 1 * 19851389991067948947523960490149123751362520928759333567092635922853538330080813342263469746788797056665467503848397303291591714463066064425966049213581929480192 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) / ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2)))) = N3.frac (83829477014858941211055958689940690055320305444750276719912818938597037336886768758121198636534916555694254905693151901061832904815673828125) (9925694995533974473761980245074561875681260464379666783546317961426769165040406671131734873394398528332733751924198651645795857231533032212983024606790964740096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G034082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G034082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G034082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((260380904213 : Int) * 1099511627776 - (1041523616851 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G034082P06LogUp - q11EdgeS003G034082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1041523616851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1041523616851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1041523616851 : Int) = (1 : Int) * 1099511627776 * (1041523616851 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G034082P06LogUp - q11EdgeS003G034082P06LogDown) / q11EdgeS003G034082P06LogDown) = N3.frac (1) (1041523616851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9925694995533974473761980245074561875681260464379666783546317961426769165040406671131734873394398528332733751924198651645795857231533032212983024606790964740096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18080203883751066603803427086952274776015230473540899145894032754704997441920445620766468843358206946894196040253771793466510463222203800 : Int) * 9925694995533974473761980245074561875681260464379666783546317961426769165040406671131734873394398528332733751924198651645795857231533032212983024606790964740096 - (83829477014858941211055958689940690055320305444750276719912818938597037336886768758121198636534916555694254905693151901061832904815673828125 : Int) * 333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071) * (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 : Int) = (-41409717518309187035196492467637357045998194170352957005157978525839918308545664125480961423296048652243491335819006040997829029884869936246838372566427904823225 : Int) * 333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071 * 9925694995533974473761980245074561875681260464379666783546317961426769165040406671131734873394398528332733751924198651645795857231533032212983024606790964740096 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) / ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2))))) = N3.frac (-41409717518309187035196492467637357045998194170352957005157978525839918308545664125480961423296048652243491335819006040997829029884869936246838372566427904823225) (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G034082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-41409717518309187035196492467637357045998194170352957005157978525839918308545664125480961423296048652243491335819006040997829029884869936246838372566427904823225 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392) * (364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000 : Int) = (232862367667255631154563577586842432823002143219403766831696548458430127903443727376759438329890373490209423204575017502740253797795848693653875888167345854994342397064542942707 : Int) * 764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) / ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2))))) + ((q11EdgeS003G034082P06LogK : Rat) * L2.lo)) = N3.frac (232862367667255631154563577586842432823002143219403766831696548458430127903443727376759438329890373490209423204575017502740253797795848693653875888167345854994342397064542942707) (364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9925694995533974473761980245074561875681260464379666783546317961426769165040406671131734873394398528332733751924198651645795857231533032212983024606790964740096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18080203883751066603803427086952274776015230473540899145894032754704997441920445620766468843358206946894196040253771793466510463222203800 : Int) * 9925694995533974473761980245074561875681260464379666783546317961426769165040406671131734873394398528332733751924198651645795857231533032212983024606790964740096 + (83829477014858941211055958689940690055320305444750276719912818938597037336886768758121198636534916555694254905693151901061832904815673828125 : Int) * 333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071) * (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 : Int) = (-41409717518309187022286753007349080099495576532102090736638651487348375693679090008937017673415486263492826745792628891420913774408124543483316105224814135291975 : Int) * 333697310609358277648858778506922204264501946842117118649797063856914066649324418196104871418379214186324407864345179063003922170526129071 * 9925694995533974473761980245074561875681260464379666783546317961426769165040406671131734873394398528332733751924198651645795857231533032212983024606790964740096 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) / ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2))))) = N3.frac (-41409717518309187022286753007349080099495576532102090736638651487348375693679090008937017673415486263492826745792628891420913774408124543483316105224814135291975) (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1041523616851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-41409717518309187022286753007349080099495576532102090736638651487348375693679090008937017673415486263492826745792628891420913774408124543483316105224814135291975 : Int) * 1041523616851 + (1 : Int) * 764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392) * (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 : Int) = (-41409717517575378875941615018716127152085790380712769727786057055347029099732328004589516782972479421980776130365330289322262767160321269631340906774423165939783 : Int) * 764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 * 1041523616851 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) / ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2))))) + ((q11EdgeS003G034082P06LogUp - q11EdgeS003G034082P06LogDown) / q11EdgeS003G034082P06LogDown)) = N3.frac (-41409717517575378875941615018716127152085790380712769727786057055347029099732328004589516782972479421980776130365330289322262767160321269631340906774423165939783) (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G034082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-41409717517575378875941615018716127152085790380712769727786057055347029099732328004589516782972479421980776130365330289322262767160321269631340906774423165939783 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392) * (364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000 : Int) = (232862367667605538152253375924577297023781140768704403381550530681106463977865801982663686503619164032783284703743911525852163073624549695198934971533183325222462100784026749453 : Int) * 764278514656116034479672478870741264427457055757234342333066483029861225708111313677143585251368686681620498898163296176726281006828043480399692894722904284987392 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) / ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2))))) + ((q11EdgeS003G034082P06LogUp - q11EdgeS003G034082P06LogDown) / q11EdgeS003G034082P06LogDown)) + ((q11EdgeS003G034082P06LogK : Rat) * L2.hi)) = N3.frac (232862367667605538152253375924577297023781140768704403381550530681106463977865801982663686503619164032783284703743911525852163073624549695198934971533183325222462100784026749453) (364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (702550251378 : Int) * 364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000 ≤ (232862367667255631154563577586842432823002143219403766831696548458430127903443727376759438329890373490209423204575017502740253797795848693653875888167345854994342397064542942707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15038339469664181983499024655859583938610095027730577486618349210828812919611506054604831734981501945576727638376950605814028474263153039787972169731484779125335069226677829632 rfl
  have hInt115 : (232862367667255631154563577586842432823002143219403766831696548458430127903443727376759438329890373490209423204575017502740253797795848693653875888167345854994342397064542942707 : Int) * 1099511627776 < ((702550251378 : Int)+1) * 364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349398055534663608505541578443363202214924343943423798702168387768589572446881391778810955604881648976063906372969530801697816640839635637618192426217165716874664930773322170367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) / ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2))))) + ((q11EdgeS003G034082P06LogK : Rat) * L2.lo))) = N3.frac (702550251378) 1099511627776 := root129_rdn_cert (702550251378 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((702550251380 : Int)-1) * 364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000 < (232862367667605538152253375924577297023781140768704403381550530681106463977865801982663686503619164032783284703743911525852163073624549695198934971533183325222462100784026749453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35328757065459633326497963661461680450133359379488770068456388614855555957812218111206773416259036685102432124443202075950592907569768124048249373756667767513817110994147606527 rfl
  have hInt119 : (232862367667605538152253375924577297023781140768704403381550530681106463977865801982663686503619164032783284703743911525852163073624549695198934971533183325222462100784026749453 : Int) * 1099511627776 ≤ (702550251380 : Int) * 364436395004327790489040603099222786153534438971154376188786736979418385366492897833415787339863150921640634011346481407511845115102788677406164595948650496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329107637938868157162542639437761105703401079591665606120330348364562829408680679722209013923604114236538201886903279331561252207533020553357915222191982728486182889005852393472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) / ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2))))) + ((q11EdgeS003G034082P06LogUp - q11EdgeS003G034082P06LogDown) / q11EdgeS003G034082P06LogDown)) + ((q11EdgeS003G034082P06LogK : Rat) * L2.hi))) = N3.frac (702550251380) 1099511627776 := root129_rup_cert (702550251380 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G034082P06LogPositive.lo = N3.frac (351275125689) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G034082P06LogPositive.hi = N3.frac (175637562845) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (702550251378 : Int) * 549755813888 = (351275125689 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) / ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2))))) + ((q11EdgeS003G034082P06LogK : Rat) * L2.lo))) = q11EdgeS003G034082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (702550251380 : Int) * 274877906944 = (175637562845 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G034082P06LogY * q11EdgeS003G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082P06LogY) * q11EdgeS003G034082P06LogP6) / ((1 : Rat) - (q11EdgeS003G034082P06LogY ^ 2))))) + ((q11EdgeS003G034082P06LogUp - q11EdgeS003G034082P06LogDown) / q11EdgeS003G034082P06LogDown)) + ((q11EdgeS003G034082P06LogK : Rat) * L2.hi))) = q11EdgeS003G034082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G034082P06LogValue : QI := ⟨((351275125689 : Rat) / 549755813888), ((175637562845 : Rat) / 274877906944)⟩
theorem q11EdgeS003G034082P06LogValue_exact : logI q11EdgeS003G034082P06LogArgument = q11EdgeS003G034082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082P06LogArgument q11EdgeS003G034082P06LogK q11EdgeS003G034082P06LogPositive q11EdgeS003G034082P06LogValue q11EdgeS003G034082P06LogK_exact q11EdgeS003G034082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P06LogArgument = N3.frac (3239940896317820350152748141983248516718241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (3239940896317820350152748141983248516718241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3239940896317820350152748141983248516718240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P06LogPositive.lo = N3.frac (351275125689) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G034082P06LogPositive.hi = N3.frac (175637562845) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G034082P06LogValue.lo = N3.frac (351275125689) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G034082P06LogValue.hi = N3.frac (175637562845) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (351275125689 : Int) * 549755813888 = (351275125689 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G034082P06LogPositive.lo = q11EdgeS003G034082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (175637562845 : Int) * 274877906944 = (175637562845 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G034082P06LogPositive.hi = q11EdgeS003G034082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082P06AtanMagnitude : Rat := ((1691596143502639045329 : Rat) / 615177522025000000000)
def q11EdgeS003G034082P06AtanReduced : Rat := ((615177522025000000000 : Rat) / 1691596143502639045329)
def q11EdgeS003G034082P06AtanRatio : Rat := ((769113944597360954671 : Rat) / 7381562096035556181316)
def q11EdgeS003G034082P06AtanDown : Rat := ((7160152165 : Rat) / 68719476736)
def q11EdgeS003G034082P06AtanUp : Rat := ((114562434641 : Rat) / 1099511627776)
def q11EdgeS003G034082P06AtanIndex : Nat := 1
theorem q11EdgeS003G034082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082P06AtanArgument = q11EdgeS003G034082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082P06AtanArgument = N3.frac (1691596143502639045329) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (1691596143502639045329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1691596143502639045329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082P06AtanMagnitude = N3.frac (1691596143502639045329) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1691596143502639045329 : Int) * 615177522025000000000 = (1691596143502639045329 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082P06AtanArgument = q11EdgeS003G034082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082P06AtanMagnitude = q11EdgeS003G034082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G034082P06AtanMagnitude = N3.frac (1691596143502639045329) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (1 : Int) * 615177522025000000000 < (1691596143502639045329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1076418621477639045328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1691596143502639045329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1691596143502639045329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 615177522025000000000 * (1691596143502639045329 : Int) = (615177522025000000000 : Int) * 1 * (1691596143502639045329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082P06AtanMagnitude) = N3.frac (615177522025000000000) (1691596143502639045329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082P06AtanReduced = N3.frac (615177522025000000000) (1691596143502639045329) := rfl
  have hInt14 : (1691596143502639045329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1691596143502639045329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615177522025000000000 : Int) * 1691596143502639045329 = (615177522025000000000 : Int) * 1691596143502639045329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082P06AtanMagnitude) = q11EdgeS003G034082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082P06AtanIndex_exact : atIdx q11EdgeS003G034082P06AtanReduced = q11EdgeS003G034082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G034082P06AtanReduced = N3.frac (615177522025000000000) (1691596143502639045329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1691596143502639045329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1691596143502639045328 rfl
  have hInt12 : (1 : Int) * 1691596143502639045329 ≤ (615177522025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3229824032697360954671 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1691596143502639045329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1691596143502639045328 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (615177522025000000000 : Int) * 8 < (3 : Int) * 1691596143502639045329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153368254307917135986 rfl
  have hBridge25 : q11EdgeS003G034082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G034082P06AtanIndex]
theorem q11EdgeS003G034082P06AtanRatio_exact : (q11EdgeS003G034082P06AtanReduced - (q11EdgeS003G034082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082P06AtanReduced * ((q11EdgeS003G034082P06AtanIndex : Rat) / 4)) = q11EdgeS003G034082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G034082P06AtanReduced = N3.frac (615177522025000000000) (1691596143502639045329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G034082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G034082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1691596143502639045329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6766384574010556181316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((615177522025000000000 : Int) * 4 - (1 : Int) * 1691596143502639045329) * (6766384574010556181316 : Int) = (769113944597360954671 : Int) * 1691596143502639045329 * 4 := rfl
  have hBridge16 : (q11EdgeS003G034082P06AtanReduced - ((q11EdgeS003G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (769113944597360954671) (6766384574010556181316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1691596143502639045329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1691596143502639045329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615177522025000000000 : Int) * (1 : Int) * (1691596143502639045329 : Int) = (153794380506250000000 : Int) * 1691596143502639045329 * 4 := rfl
  have hBridge22 : (q11EdgeS003G034082P06AtanReduced * ((q11EdgeS003G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (153794380506250000000) (1691596143502639045329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1691596143502639045329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1691596143502639045329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1691596143502639045329 + (153794380506250000000 : Int) * 1) * (1691596143502639045329 : Int) = (1845390524008889045329 : Int) * 1 * 1691596143502639045329 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082P06AtanReduced * ((q11EdgeS003G034082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1845390524008889045329) (1691596143502639045329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6766384574010556181316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1691596143502639045329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7381562096035556181316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1845390524008889045329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (769113944597360954671 : Int) * 1691596143502639045329 * (7381562096035556181316 : Int) = (769113944597360954671 : Int) * 6766384574010556181316 * (1845390524008889045329 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P06AtanReduced - ((q11EdgeS003G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P06AtanReduced * ((q11EdgeS003G034082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (769113944597360954671) (7381562096035556181316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082P06AtanRatio = N3.frac (769113944597360954671) (7381562096035556181316) := rfl
  have hInt35 : (7381562096035556181316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7381562096035556181316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (769113944597360954671 : Int) * 7381562096035556181316 = (769113944597360954671 : Int) * 7381562096035556181316 := rfl
  have hBridge38 : ((q11EdgeS003G034082P06AtanReduced - ((q11EdgeS003G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P06AtanReduced * ((q11EdgeS003G034082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082P06AtanDown_exact : rdn q11EdgeS003G034082P06AtanRatio = q11EdgeS003G034082P06AtanDown := by
  have hBridge1 : q11EdgeS003G034082P06AtanRatio = N3.frac (769113944597360954671) (7381562096035556181316) := rfl
  have hInt2 : 0 < (7381562096035556181316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114562434640 : Int) * 7381562096035556181316 ≤ (769113944597360954671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1289816046074321355456 rfl
  have hInt4 : (769113944597360954671 : Int) * 1099511627776 < ((114562434640 : Int)+1) * 7381562096035556181316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6091746049961234825859 rfl
  have hBridge5 : (rdn q11EdgeS003G034082P06AtanRatio) = N3.frac (114562434640) 1099511627776 := root129_rdn_cert (114562434640 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114562434640 : Int) * 68719476736 = (7160152165 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082P06AtanRatio) = q11EdgeS003G034082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082P06AtanUp_exact : rup q11EdgeS003G034082P06AtanRatio = q11EdgeS003G034082P06AtanUp := by
  have hBridge1 : q11EdgeS003G034082P06AtanRatio = N3.frac (769113944597360954671) (7381562096035556181316) := rfl
  have hInt2 : 0 < (7381562096035556181316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114562434641 : Int)-1) * 7381562096035556181316 < (769113944597360954671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289816046074321355455 rfl
  have hInt4 : (769113944597360954671 : Int) * 1099511627776 ≤ (114562434641 : Int) * 7381562096035556181316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6091746049961234825860 rfl
  have hBridge5 : (rup q11EdgeS003G034082P06AtanRatio) = N3.frac (114562434641) 1099511627776 := root129_rup_cert (114562434641 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P06AtanUp = N3.frac (114562434641) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114562434641 : Int) * 1099511627776 = (114562434641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082P06AtanRatio) = q11EdgeS003G034082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082P06AtanH0 : Rat := ((1621688351557409290125381069582035848819950155699544051283366781847765786313905486329370757109018010658387862393 : Rat) / (693 * 2 ^ 360))
def q11EdgeS003G034082P06AtanH1 : Rat := ((114139102883601592261183206027314955893431035204799741402000713100443801029994616081369951 : Rat) / (693 * 2 ^ 288))
def q11EdgeS003G034082P06AtanH2 : Rat := ((72420216085740763928669389660591284137629850402270962989113409238573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS003G034082P06AtanH3 : Rat := ((2189297259338109022384606200593033425239713359 : Rat) / (693 * 2 ^ 144))
def q11EdgeS003G034082P06AtanH4 : Rat := ((51484621300332509665631 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G034082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P06AtanP1 : Rat := ((51267779025954187225 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G034082P06AtanP2 : Rat := ((2628385166254068070225466384510353200625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G034082P06AtanP3 : Rat := ((134751469898609420379646525385532013608110708794899237015625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G034082P06AtanP4 : Rat := ((6908408582184425049934274825265421570262425613446403525175950969388181500390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G034082P06AtanP5 : Rat := ((354178764612436570470905733491945392165589920107254131027565025008745686900836082535294691884765625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G034082P06AtanP6 : Rat := ((18157958639835840714290704387936748467989699166428130075394712407621951238174052014880777658577848633022770156494140625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G034082P06AtanH6_exact : hsum (-q11EdgeS003G034082P06AtanDown ^ 2) 6 0 = q11EdgeS003G034082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge8 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (-51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082P06AtanH5_exact : hsum (-q11EdgeS003G034082P06AtanDown ^ 2) 5 1 = q11EdgeS003G034082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge8 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (-51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-51267779025954187225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH6)) = q11EdgeS003G034082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P06AtanDown ^ 2) 5 0 q11EdgeS003G034082P06AtanH6 q11EdgeS003G034082P06AtanH5 q11EdgeS003G034082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_61c38a9dad4b5339 : q11EdgeS003G034082P06AtanH4 = N3.frac (51484621300332509665631) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanH4_exact : hsum (-q11EdgeS003G034082P06AtanDown ^ 2) 4 2 = q11EdgeS003G034082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge8 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (-51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P06AtanH4 = N3.frac (51484621300332509665631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_61c38a9dad4b5339
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-51267779025954187225 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-51267779025954187225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH5) = N3.frac (-51267779025954187225) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-51267779025954187225 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51484621300332509665631 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH5)) = N3.frac (51484621300332509665631) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51484621300332509665631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51484621300332509665631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH5)) = q11EdgeS003G034082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P06AtanDown ^ 2) 4 1 q11EdgeS003G034082P06AtanH5 q11EdgeS003G034082P06AtanH4 q11EdgeS003G034082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1a647310f9688c98 : q11EdgeS003G034082P06AtanH3 = N3.frac (2189297259338109022384606200593033425239713359) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanH3_exact : hsum (-q11EdgeS003G034082P06AtanDown ^ 2) 3 3 = q11EdgeS003G034082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge8 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (-51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P06AtanH3 = N3.frac (2189297259338109022384606200593033425239713359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_1a647310f9688c98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P06AtanH4 = N3.frac (51484621300332509665631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_61c38a9dad4b5339
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-51267779025954187225 : Int) * (51484621300332509665631 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2639502188060381232489986914164909121763975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH4) = N3.frac (-2639502188060381232489986914164909121763975) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2639502188060381232489986914164909121763975 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2189297259338109022384606200593033425239713359 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH4)) = N3.frac (2189297259338109022384606200593033425239713359) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2189297259338109022384606200593033425239713359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2189297259338109022384606200593033425239713359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH4)) = q11EdgeS003G034082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P06AtanDown ^ 2) 3 2 q11EdgeS003G034082P06AtanH4 q11EdgeS003G034082P06AtanH3 q11EdgeS003G034082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_49c5ba75b5645e22 : q11EdgeS003G034082P06AtanH2 = N3.frac (72420216085740763928669389660591284137629850402270962989113409238573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanH2_exact : hsum (-q11EdgeS003G034082P06AtanDown ^ 2) 2 4 = q11EdgeS003G034082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge8 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (-51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P06AtanH2 = N3.frac (72420216085740763928669389660591284137629850402270962989113409238573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_49c5ba75b5645e22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P06AtanH3 = N3.frac (2189297259338109022384606200593033425239713359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_1a647310f9688c98
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-51267779025954187225 : Int) * (2189297259338109022384606200593033425239713359 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-112240408113873290597560704838465091872890142061914222024819638775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH3) = N3.frac (-112240408113873290597560704838465091872890142061914222024819638775) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-112240408113873290597560704838465091872890142061914222024819638775 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72420216085740763928669389660591284137629850402270962989113409238573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH3)) = N3.frac (72420216085740763928669389660591284137629850402270962989113409238573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72420216085740763928669389660591284137629850402270962989113409238573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72420216085740763928669389660591284137629850402270962989113409238573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH3)) = q11EdgeS003G034082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P06AtanDown ^ 2) 2 3 q11EdgeS003G034082P06AtanH3 q11EdgeS003G034082P06AtanH2 q11EdgeS003G034082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_91e7034ec72a5ef3 : q11EdgeS003G034082P06AtanH1 = N3.frac (114139102883601592261183206027314955893431035204799741402000713100443801029994616081369951) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanH1_exact : hsum (-q11EdgeS003G034082P06AtanDown ^ 2) 1 5 = q11EdgeS003G034082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge8 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (-51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P06AtanH1 = N3.frac (114139102883601592261183206027314955893431035204799741402000713100443801029994616081369951) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_91e7034ec72a5ef3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P06AtanH2 = N3.frac (72420216085740763928669389660591284137629850402270962989113409238573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_49c5ba75b5645e22
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-51267779025954187225 : Int) * (72420216085740763928669389660591284137629850402270962989113409238573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-742564727059122076710093294600658169774335629387581326746465561876042779900593666765985 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH2) = N3.frac (-742564727059122076710093294600658169774335629387581326746465561876042779900593666765985) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-742564727059122076710093294600658169774335629387581326746465561876042779900593666765985 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114139102883601592261183206027314955893431035204799741402000713100443801029994616081369951 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH2)) = N3.frac (114139102883601592261183206027314955893431035204799741402000713100443801029994616081369951) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114139102883601592261183206027314955893431035204799741402000713100443801029994616081369951 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114139102883601592261183206027314955893431035204799741402000713100443801029994616081369951 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH2)) = q11EdgeS003G034082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P06AtanDown ^ 2) 1 4 q11EdgeS003G034082P06AtanH2 q11EdgeS003G034082P06AtanH1 q11EdgeS003G034082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a193f8e6e6ae16b1 : q11EdgeS003G034082P06AtanH0 = N3.frac (1621688351557409290125381069582035848819950155699544051283366781847765786313905486329370757109018010658387862393) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanH0_exact : hsum (-q11EdgeS003G034082P06AtanDown ^ 2) 0 6 = q11EdgeS003G034082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge8 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (-51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P06AtanH0 = N3.frac (1621688351557409290125381069582035848819950155699544051283366781847765786313905486329370757109018010658387862393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a193f8e6e6ae16b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P06AtanH1 = N3.frac (114139102883601592261183206027314955893431035204799741402000713100443801029994616081369951) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_91e7034ec72a5ef3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-51267779025954187225 : Int) * (114139102883601592261183206027314955893431035204799741402000713100443801029994616081369951 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-5851658304857136802028983992974711151397850693921619116785861424055068090518164990972648771626700542743075975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH1) = N3.frac (-5851658304857136802028983992974711151397850693921619116785861424055068090518164990972648771626700542743075975) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-5851658304857136802028983992974711151397850693921619116785861424055068090518164990972648771626700542743075975 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1621688351557409290125381069582035848819950155699544051283366781847765786313905486329370757109018010658387862393 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH1)) = N3.frac (1621688351557409290125381069582035848819950155699544051283366781847765786313905486329370757109018010658387862393) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1621688351557409290125381069582035848819950155699544051283366781847765786313905486329370757109018010658387862393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1621688351557409290125381069582035848819950155699544051283366781847765786313905486329370757109018010658387862393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P06AtanDown ^ 2)) * q11EdgeS003G034082P06AtanH1)) = q11EdgeS003G034082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P06AtanDown ^ 2) 0 5 q11EdgeS003G034082P06AtanH1 q11EdgeS003G034082P06AtanH0 q11EdgeS003G034082P06AtanH1_exact hBridge33
theorem q11EdgeS003G034082P06AtanP0_exact : (q11EdgeS003G034082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G034082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_49dd95b9bbf132ed : q11EdgeS003G034082P06AtanP1 = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanP1_exact : (q11EdgeS003G034082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G034082P06AtanP1 = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_49dd95b9bbf132ed
  have hBridge2 : q11EdgeS003G034082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge10 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (51267779025954187225 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P06AtanP0 * (q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51267779025954187225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (51267779025954187225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P06AtanP0 * (q11EdgeS003G034082P06AtanDown ^ 2)) = q11EdgeS003G034082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06AtanDown ^ 2) 0 q11EdgeS003G034082P06AtanP0 q11EdgeS003G034082P06AtanP1 q11EdgeS003G034082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e9c7849d46c93bea : q11EdgeS003G034082P06AtanP2 = N3.frac (2628385166254068070225466384510353200625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanP2_exact : (q11EdgeS003G034082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G034082P06AtanP2 = N3.frac (2628385166254068070225466384510353200625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e9c7849d46c93bea
  have hBridge2 : q11EdgeS003G034082P06AtanP1 = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_49dd95b9bbf132ed
  have hBridge3 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge10 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51267779025954187225 : Int) * (51267779025954187225 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2628385166254068070225466384510353200625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P06AtanP1 * (q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (2628385166254068070225466384510353200625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2628385166254068070225466384510353200625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2628385166254068070225466384510353200625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P06AtanP1 * (q11EdgeS003G034082P06AtanDown ^ 2)) = q11EdgeS003G034082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06AtanDown ^ 2) 1 q11EdgeS003G034082P06AtanP1 q11EdgeS003G034082P06AtanP2 q11EdgeS003G034082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8e742559be1ff5cd : q11EdgeS003G034082P06AtanP3 = N3.frac (134751469898609420379646525385532013608110708794899237015625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanP3_exact : (q11EdgeS003G034082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G034082P06AtanP3 = N3.frac (134751469898609420379646525385532013608110708794899237015625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8e742559be1ff5cd
  have hBridge2 : q11EdgeS003G034082P06AtanP2 = N3.frac (2628385166254068070225466384510353200625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e9c7849d46c93bea
  have hBridge3 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge10 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2628385166254068070225466384510353200625 : Int) * (51267779025954187225 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (134751469898609420379646525385532013608110708794899237015625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P06AtanP2 * (q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (134751469898609420379646525385532013608110708794899237015625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134751469898609420379646525385532013608110708794899237015625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (134751469898609420379646525385532013608110708794899237015625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P06AtanP2 * (q11EdgeS003G034082P06AtanDown ^ 2)) = q11EdgeS003G034082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06AtanDown ^ 2) 2 q11EdgeS003G034082P06AtanP2 q11EdgeS003G034082P06AtanP3 q11EdgeS003G034082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_221ae4dd4d09e566 : q11EdgeS003G034082P06AtanP4 = N3.frac (6908408582184425049934274825265421570262425613446403525175950969388181500390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanP4_exact : (q11EdgeS003G034082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G034082P06AtanP4 = N3.frac (6908408582184425049934274825265421570262425613446403525175950969388181500390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_221ae4dd4d09e566
  have hBridge2 : q11EdgeS003G034082P06AtanP3 = N3.frac (134751469898609420379646525385532013608110708794899237015625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8e742559be1ff5cd
  have hBridge3 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge10 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134751469898609420379646525385532013608110708794899237015625 : Int) * (51267779025954187225 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (6908408582184425049934274825265421570262425613446403525175950969388181500390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P06AtanP3 * (q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (6908408582184425049934274825265421570262425613446403525175950969388181500390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6908408582184425049934274825265421570262425613446403525175950969388181500390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (6908408582184425049934274825265421570262425613446403525175950969388181500390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P06AtanP3 * (q11EdgeS003G034082P06AtanDown ^ 2)) = q11EdgeS003G034082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06AtanDown ^ 2) 3 q11EdgeS003G034082P06AtanP3 q11EdgeS003G034082P06AtanP4 q11EdgeS003G034082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b3c417049304ae3e : q11EdgeS003G034082P06AtanP5 = N3.frac (354178764612436570470905733491945392165589920107254131027565025008745686900836082535294691884765625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanP5_exact : (q11EdgeS003G034082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G034082P06AtanP5 = N3.frac (354178764612436570470905733491945392165589920107254131027565025008745686900836082535294691884765625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b3c417049304ae3e
  have hBridge2 : q11EdgeS003G034082P06AtanP4 = N3.frac (6908408582184425049934274825265421570262425613446403525175950969388181500390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_221ae4dd4d09e566
  have hBridge3 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge10 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6908408582184425049934274825265421570262425613446403525175950969388181500390625 : Int) * (51267779025954187225 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (354178764612436570470905733491945392165589920107254131027565025008745686900836082535294691884765625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P06AtanP4 * (q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (354178764612436570470905733491945392165589920107254131027565025008745686900836082535294691884765625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (354178764612436570470905733491945392165589920107254131027565025008745686900836082535294691884765625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (354178764612436570470905733491945392165589920107254131027565025008745686900836082535294691884765625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P06AtanP4 * (q11EdgeS003G034082P06AtanDown ^ 2)) = q11EdgeS003G034082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06AtanDown ^ 2) 4 q11EdgeS003G034082P06AtanP4 q11EdgeS003G034082P06AtanP5 q11EdgeS003G034082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_10d5c766b397e871 : q11EdgeS003G034082P06AtanP6 = N3.frac (18157958639835840714290704387936748467989699166428130075394712407621951238174052014880777658577848633022770156494140625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanP6_exact : (q11EdgeS003G034082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G034082P06AtanP6 = N3.frac (18157958639835840714290704387936748467989699166428130075394712407621951238174052014880777658577848633022770156494140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_10d5c766b397e871
  have hBridge2 : q11EdgeS003G034082P06AtanP5 = N3.frac (354178764612436570470905733491945392165589920107254131027565025008745686900836082535294691884765625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b3c417049304ae3e
  have hBridge3 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7160152165 : Int) * (7160152165 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (51267779025954187225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P06AtanDown ^ 2) = (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanDown) := pow_two q11EdgeS003G034082P06AtanDown
  have hBridge10 : (q11EdgeS003G034082P06AtanDown ^ 2) = N3.frac (51267779025954187225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (354178764612436570470905733491945392165589920107254131027565025008745686900836082535294691884765625 : Int) * (51267779025954187225 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (18157958639835840714290704387936748467989699166428130075394712407621951238174052014880777658577848633022770156494140625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P06AtanP5 * (q11EdgeS003G034082P06AtanDown ^ 2)) = N3.frac (18157958639835840714290704387936748467989699166428130075394712407621951238174052014880777658577848633022770156494140625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18157958639835840714290704387936748467989699166428130075394712407621951238174052014880777658577848633022770156494140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (18157958639835840714290704387936748467989699166428130075394712407621951238174052014880777658577848633022770156494140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P06AtanP5 * (q11EdgeS003G034082P06AtanDown ^ 2)) = q11EdgeS003G034082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P06AtanDown ^ 2) 5 q11EdgeS003G034082P06AtanP5 q11EdgeS003G034082P06AtanP6 q11EdgeS003G034082P06AtanP5_exact hBridge19
def q11EdgeS003G034082P06AtanSeries : QI := ⟨((712841030266700310606576941020299401986950134172898465053583647202497866569747639118378328562716496685236979887773566810171243603719351757124935 : Rat) / (9009 * 2 ^ 468)), ((712841030273125254978318209743272028227765641632827806169069129996160046546886051492733666279893382341728392694346557630686286807362147573615289 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS003G034082P06AtanShifted : QI := ⟨((1141980266468880949286972612900875725013506290607974583225003124864821753905274603136797449951258721131719794945509758168355744869664964869624177057058116517619 : Rat) / (4295825958251953125 * 2 ^ 468)), ((1141980266471944601509354971882741349108285653677923771926113874702924565315196364178291700630602084936499334554455941019242274484705181021676883119128841109773 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS003G034082P06AtanPositive : QI := ⟨((4000877646051612112253256093286708294717349292954756574172547170675221264146717332568775902479376987988946135866191478001707260135670249751133498494976348307187 : Rat) / (4295825958251953125 * 2 ^ 468)), ((4000877646054675764492008677436521725004525801487863344998637808059404196569328956621316101525254356521839813414838400757936063643587595895694237622227546489101 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS003G034082P06AtanValue : QI := ⟨((1343601400717 : Rat) / 1099511627776), ((1343601400719 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_091b38c623cbcc1d : q11EdgeS003G034082P06AtanSeries.lo = N3.frac (712841030266700310606576941020299401986950134172898465053583647202497866569747639118378328562716496685236979887773566810171243603719351757124935) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2fa78e1def67449e : q11EdgeS003G034082P06AtanSeries.hi = N3.frac (712841030273125254978318209743272028227765641632827806169069129996160046546886051492733666279893382341728392694346557630686286807362147573615289) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanSeries_exact : atser q11EdgeS003G034082P06AtanRatio = q11EdgeS003G034082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082P06AtanRatio q11EdgeS003G034082P06AtanDown q11EdgeS003G034082P06AtanUp q11EdgeS003G034082P06AtanH0 q11EdgeS003G034082P06AtanP6 q11EdgeS003G034082P06AtanSeries
    q11EdgeS003G034082P06AtanDown_exact q11EdgeS003G034082P06AtanUp_exact q11EdgeS003G034082P06AtanH0_exact q11EdgeS003G034082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P06AtanDown = N3.frac (7160152165) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G034082P06AtanUp = N3.frac (114562434641) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P06AtanH0 = N3.frac (1621688351557409290125381069582035848819950155699544051283366781847765786313905486329370757109018010658387862393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a193f8e6e6ae16b1
  have hBridge7 : q11EdgeS003G034082P06AtanP6 = N3.frac (18157958639835840714290704387936748467989699166428130075394712407621951238174052014880777658577848633022770156494140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_10d5c766b397e871
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (7160152165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7160152165 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G034082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (7160152165 : Int) * (1621688351557409290125381069582035848819950155699544051283366781847765786313905486329370757109018010658387862393 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (11611535361359065250482360386817829628035778802524177428309469691536362895288437737546621929601824450039648928322961030845 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanH0) = N3.frac (11611535361359065250482360386817829628035778802524177428309469691536362895288437737546621929601824450039648928322961030845) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7160152165 : Int) * (18157958639835840714290704387936748467989699166428130075394712407621951238174052014880777658577848633022770156494140625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (130013746867001050135023733462660309426136877684199070876239063274986676659536369181171212368949813710780278230318909805908203125 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanP6) = N3.frac (130013746867001050135023733462660309426136877684199070876239063274986676659536369181171212368949813710780278230318909805908203125) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (130013746867001050135023733462660309426136877684199070876239063274986676659536369181171212368949813710780278230318909805908203125 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (130013746867001050135023733462660309426136877684199070876239063274986676659536369181171212368949813710780278230318909805908203125 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanP6) / (13 : Rat)) = N3.frac (130013746867001050135023733462660309426136877684199070876239063274986676659536369181171212368949813710780278230318909805908203125) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((11611535361359065250482360386817829628035778802524177428309469691536362895288437737546621929601824450039648928322961030845 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (130013746867001050135023733462660309426136877684199070876239063274986676659536369181171212368949813710780278230318909805908203125 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (712841030266700310606576941020299401986950134172898465053583647202497866569747639118378328562716496685236979887773566810171243603719351757124935 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanH0) - ((q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanP6) / (13 : Rat))) = N3.frac (712841030266700310606576941020299401986950134172898465053583647202497866569747639118378328562716496685236979887773566810171243603719351757124935) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((11611535361359065250482360386817829628035778802524177428309469691536362895288437737546621929601824450039648928322961030845 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (130013746867001050135023733462660309426136877684199070876239063274986676659536369181171212368949813710780278230318909805908203125 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (712841030266880509659734604475786544881529381361763090766053947114732333911446770652228445970401599985580344329576708275798465612710340526656185 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanH0) + ((q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanP6) / (13 : Rat))) = N3.frac (712841030266880509659734604475786544881529381361763090766053947114732333911446770652228445970401599985580344329576708275798465612710340526656185) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((114562434641 : Int) * 68719476736 - (7160152165 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS003G034082P06AtanUp - q11EdgeS003G034082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((712841030266880509659734604475786544881529381361763090766053947114732333911446770652228445970401599985580344329576708275798465612710340526656185 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (712841030273125254978318209743272028227765641632827806169069129996160046546886051492733666279893382341728392694346557630686286807362147573615289 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanH0) + ((q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P06AtanUp - q11EdgeS003G034082P06AtanDown)) = N3.frac (712841030273125254978318209743272028227765641632827806169069129996160046546886051492733666279893382341728392694346557630686286807362147573615289) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G034082P06AtanSeries.lo = N3.frac (712841030266700310606576941020299401986950134172898465053583647202497866569747639118378328562716496685236979887773566810171243603719351757124935) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_091b38c623cbcc1d
  have hBridge52 : q11EdgeS003G034082P06AtanSeries.hi = N3.frac (712841030273125254978318209743272028227765641632827806169069129996160046546886051492733666279893382341728392694346557630686286807362147573615289) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2fa78e1def67449e
  have hInt53 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (712841030266700310606576941020299401986950134172898465053583647202497866569747639118378328562716496685236979887773566810171243603719351757124935 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (712841030266700310606576941020299401986950134172898465053583647202497866569747639118378328562716496685236979887773566810171243603719351757124935 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanH0) - ((q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanP6) / (13 : Rat))) = q11EdgeS003G034082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (712841030273125254978318209743272028227765641632827806169069129996160046546886051492733666279893382341728392694346557630686286807362147573615289 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (712841030273125254978318209743272028227765641632827806169069129996160046546886051492733666279893382341728392694346557630686286807362147573615289 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanH0) + ((q11EdgeS003G034082P06AtanDown * q11EdgeS003G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P06AtanUp - q11EdgeS003G034082P06AtanDown)) = q11EdgeS003G034082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d4063c5815c6e8df : q11EdgeS003G034082P06AtanShifted.lo = N3.frac (1141980266468880949286972612900875725013506290607974583225003124864821753905274603136797449951258721131719794945509758168355744869664964869624177057058116517619) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d399bb6cca2f4f9d : q11EdgeS003G034082P06AtanShifted.hi = N3.frac (1141980266471944601509354971882741349108285653677923771926113874702924565315196364178291700630602084936499334554455941019242274484705181021676883119128841109773) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanShifted_exact : atanS q11EdgeS003G034082P06AtanReduced = q11EdgeS003G034082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082P06AtanReduced q11EdgeS003G034082P06AtanRatio q11EdgeS003G034082P06AtanIndex q11EdgeS003G034082P06AtanSeries q11EdgeS003G034082P06AtanShifted
    q11EdgeS003G034082P06AtanIndex_exact q11EdgeS003G034082P06AtanRatio_exact q11EdgeS003G034082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082P06AtanSeries.lo = N3.frac (712841030266700310606576941020299401986950134172898465053583647202497866569747639118378328562716496685236979887773566810171243603719351757124935) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_091b38c623cbcc1d
  have hBridge9 : q11EdgeS003G034082P06AtanSeries.hi = N3.frac (712841030273125254978318209743272028227765641632827806169069129996160046546886051492733666279893382341728392694346557630686286807362147573615289) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2fa78e1def67449e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (712841030266700310606576941020299401986950134172898465053583647202497866569747639118378328562716496685236979887773566810171243603719351757124935 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1141980266468880949286972612900875725013506290607974583225003124864821753905274603136797449951258721131719794945509758168355744869664964869624177057058116517619 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G034082P06AtanSeries.lo) = N3.frac (1141980266468880949286972612900875725013506290607974583225003124864821753905274603136797449951258721131719794945509758168355744869664964869624177057058116517619) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (712841030273125254978318209743272028227765641632827806169069129996160046546886051492733666279893382341728392694346557630686286807362147573615289 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1141980266471944601509354971882741349108285653677923771926113874702924565315196364178291700630602084936499334554455941019242274484705181021676883119128841109773 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G034082P06AtanSeries.hi) = N3.frac (1141980266471944601509354971882741349108285653677923771926113874702924565315196364178291700630602084936499334554455941019242274484705181021676883119128841109773) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082P06AtanShifted.lo = N3.frac (1141980266468880949286972612900875725013506290607974583225003124864821753905274603136797449951258721131719794945509758168355744869664964869624177057058116517619) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d4063c5815c6e8df
  have hBridge21 : q11EdgeS003G034082P06AtanShifted.hi = N3.frac (1141980266471944601509354971882741349108285653677923771926113874702924565315196364178291700630602084936499334554455941019242274484705181021676883119128841109773) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d399bb6cca2f4f9d
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1141980266468880949286972612900875725013506290607974583225003124864821753905274603136797449951258721131719794945509758168355744869664964869624177057058116517619 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1141980266468880949286972612900875725013506290607974583225003124864821753905274603136797449951258721131719794945509758168355744869664964869624177057058116517619 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G034082P06AtanSeries.lo) = q11EdgeS003G034082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1141980266471944601509354971882741349108285653677923771926113874702924565315196364178291700630602084936499334554455941019242274484705181021676883119128841109773 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1141980266471944601509354971882741349108285653677923771926113874702924565315196364178291700630602084936499334554455941019242274484705181021676883119128841109773 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G034082P06AtanSeries.hi) = q11EdgeS003G034082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0c815f6acdbde950 : q11EdgeS003G034082P06AtanPositive.lo = N3.frac (4000877646051612112253256093286708294717349292954756574172547170675221264146717332568775902479376987988946135866191478001707260135670249751133498494976348307187) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29eb6b35090954a4 : q11EdgeS003G034082P06AtanPositive.hi = N3.frac (4000877646054675764492008677436521725004525801487863344998637808059404196569328956621316101525254356521839813414838400757936063643587595895694237622227546489101) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P06AtanPositive_exact : atanP q11EdgeS003G034082P06AtanMagnitude = q11EdgeS003G034082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082P06AtanMagnitude q11EdgeS003G034082P06AtanReduced q11EdgeS003G034082P06AtanShifted q11EdgeS003G034082P06AtanPositive
    q11EdgeS003G034082P06AtanReduced_exact q11EdgeS003G034082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P06AtanMagnitude = N3.frac (1691596143502639045329) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (1 : Int) * 615177522025000000000 < (1691596143502639045329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1076418621477639045328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082P06AtanShifted.lo = N3.frac (1141980266468880949286972612900875725013506290607974583225003124864821753905274603136797449951258721131719794945509758168355744869664964869624177057058116517619) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d4063c5815c6e8df
  have hBridge24 : q11EdgeS003G034082P06AtanShifted.hi = N3.frac (1141980266471944601509354971882741349108285653677923771926113874702924565315196364178291700630602084936499334554455941019242274484705181021676883119128841109773) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d399bb6cca2f4f9d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1141980266471944601509354971882741349108285653677923771926113874702924565315196364178291700630602084936499334554455941019242274484705181021676883119128841109773 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4000877646051612112253256093286708294717349292954756574172547170675221264146717332568775902479376987988946135866191478001707260135670249751133498494976348307187 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P06AtanShifted.hi) = N3.frac (4000877646051612112253256093286708294717349292954756574172547170675221264146717332568775902479376987988946135866191478001707260135670249751133498494976348307187) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1141980266468880949286972612900875725013506290607974583225003124864821753905274603136797449951258721131719794945509758168355744869664964869624177057058116517619 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4000877646054675764492008677436521725004525801487863344998637808059404196569328956621316101525254356521839813414838400757936063643587595895694237622227546489101 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P06AtanShifted.lo) = N3.frac (4000877646054675764492008677436521725004525801487863344998637808059404196569328956621316101525254356521839813414838400757936063643587595895694237622227546489101) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082P06AtanPositive.lo = N3.frac (4000877646051612112253256093286708294717349292954756574172547170675221264146717332568775902479376987988946135866191478001707260135670249751133498494976348307187) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c815f6acdbde950
  have hBridge46 : q11EdgeS003G034082P06AtanPositive.hi = N3.frac (4000877646054675764492008677436521725004525801487863344998637808059404196569328956621316101525254356521839813414838400757936063643587595895694237622227546489101) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_29eb6b35090954a4
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (4000877646051612112253256093286708294717349292954756574172547170675221264146717332568775902479376987988946135866191478001707260135670249751133498494976348307187 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4000877646051612112253256093286708294717349292954756574172547170675221264146717332568775902479376987988946135866191478001707260135670249751133498494976348307187 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P06AtanShifted.hi) = q11EdgeS003G034082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (4000877646054675764492008677436521725004525801487863344998637808059404196569328956621316101525254356521839813414838400757936063643587595895694237622227546489101 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4000877646054675764492008677436521725004525801487863344998637808059404196569328956621316101525254356521839813414838400757936063643587595895694237622227546489101 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P06AtanShifted.lo) = q11EdgeS003G034082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082P06AtanValue_exact : atanI q11EdgeS003G034082P06AtanArgument = q11EdgeS003G034082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082P06AtanArgument q11EdgeS003G034082P06AtanMagnitude q11EdgeS003G034082P06AtanPositive q11EdgeS003G034082P06AtanValue
    q11EdgeS003G034082P06AtanMagnitude_exact q11EdgeS003G034082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P06AtanArgument = N3.frac (1691596143502639045329) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (1691596143502639045329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1691596143502639045329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P06AtanPositive.lo = N3.frac (4000877646051612112253256093286708294717349292954756574172547170675221264146717332568775902479376987988946135866191478001707260135670249751133498494976348307187) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c815f6acdbde950
  have hBridge10 : q11EdgeS003G034082P06AtanPositive.hi = N3.frac (4000877646054675764492008677436521725004525801487863344998637808059404196569328956621316101525254356521839813414838400757936063643587595895694237622227546489101) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_29eb6b35090954a4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1343601400717 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (4000877646051612112253256093286708294717349292954756574172547170675221264146717332568775902479376987988946135866191478001707260135670249751133498494976348307187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1347418362125034235673330825166210451368194518501725211619131466376266198516234880289902210246727784306994281619456848600815784853006259709090885855520449626112 rfl
  have hInt13 : (4000877646051612112253256093286708294717349292954756574172547170675221264146717332568775902479376987988946135866191478001707260135670249751133498494976348307187 : Int) * 1099511627776 < ((1343601400717 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1926626671464527002806098267465305973627782990714298990918841135832923474790566065332925377693420196761460496955969149900790828183088458242909114144479550373887 rfl
  have hBridge14 : (rdn q11EdgeS003G034082P06AtanPositive.lo) = N3.frac (1343601400717) 1099511627776 := root129_rdn_cert (1343601400717 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1343601400719 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (4000877646054675764492008677436521725004525801487863344998637808059404196569328956621316101525254356521839813414838400757936063643587595895694237622227546489101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1441894588505913383481683514294436062636796586687605929877493567909790436276861935274742199987948204290182969038499038186269334888927628062749399298154352869375 rfl
  have hInt17 : (4000877646054675764492008677436521725004525801487863344998637808059404196569328956621316101525254356521839813414838400757936063643587595895694237622227546489101 : Int) * 1099511627776 ≤ (1343601400719 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1832150445083647854997745578337080362359180922528418272660479034299399237029939010348085387952199776778271809536926960315337278147167089889250600701845647130624 rfl
  have hBridge18 : (rup q11EdgeS003G034082P06AtanPositive.hi) = N3.frac (1343601400719) 1099511627776 := root129_rup_cert (1343601400719 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082P06AtanValue.lo = N3.frac (1343601400717) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G034082P06AtanValue.hi = N3.frac (1343601400719) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1343601400717 : Int) * 1099511627776 = (1343601400717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082P06AtanPositive.lo) = q11EdgeS003G034082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1343601400719 : Int) * 1099511627776 = (1343601400719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082P06AtanPositive.hi) = q11EdgeS003G034082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082P06 : EV := ⟨⟨((-335818387977 : Rat) / 1099511627776), ((-167909193987 : Rat) / 549755813888)⟩, ⟨((351275125689 : Rat) / 1099511627776), ((175637562845 : Rat) / 549755813888)⟩, ⟨((1343601400717 : Rat) / 1099511627776), ((1343601400719 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G034082P06AtU_exact : edge q11EdgeS003G034082P06U q11EdgeS003G034082Y = q11EdgeS003G034082P06 := by
  refine q11Edge082_exact q11EdgeS003G034082P06U q11EdgeS003G034082Y q11EdgeS003G034082P06LogArgument q11EdgeS003G034082P06AtanArgument q11EdgeS003G034082P06LogValue q11EdgeS003G034082P06AtanValue q11EdgeS003G034082P06
    q11EdgeS003G034082P06LogArgument_exact q11EdgeS003G034082P06AtanArgument_exact q11EdgeS003G034082P06LogValue_exact q11EdgeS003G034082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P06U = N3.frac (1691596143502639045329) (1307732443485794605000) := rfl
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
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (1691596143502639045329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1691596143502639045329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082P06LogValue.lo = N3.frac (351275125689) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G034082P06LogValue.hi = N3.frac (175637562845) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (351275125689 : Int) * (1099511627776 : Int) = (351275125689 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.lo) = N3.frac (351275125689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (175637562845 : Int) * (549755813888 : Int) = (175637562845 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.hi) = N3.frac (175637562845) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082P06AtanValue.lo = N3.frac (1343601400717) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G034082P06AtanValue.hi = N3.frac (1343601400719) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((351275125689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-748236502087 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.lo) - (1 : Rat)) = N3.frac (-748236502087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1691596143502639045329 : Int) * (-748236502087 : Int) * (1437867027632551953676348948480000 : Int) = (-1265713981358273531530319996101623 : Int) * 1307732443485794605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1265713981358273531530319996101623) (1437867027632551953676348948480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (1343601400717 : Int) * (4493334461351724855238590464 : Int) = (2582979313382509744662265625 : Int) * 261546488697158921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082P06AtanValue.lo) = N3.frac (2582979313382509744662265625) (4493334461351724855238590464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1265713981358273531530319996101623 : Int) * 4493334461351724855238590464 + (2582979313382509744662265625 : Int) * 1437867027632551953676348948480000) * (1437867027632551953676348948480000 : Int) = (-439160601075870413238394996101623 : Int) * 1437867027632551953676348948480000 * 4493334461351724855238590464 := rfl
  have hBridge57 : ((q11EdgeS003G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P06AtanValue.lo)) = N3.frac (-439160601075870413238394996101623) (1437867027632551953676348948480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((175637562845 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-374118251043 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.hi) - (1 : Rat)) = N3.frac (-374118251043) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1691596143502639045329 : Int) * (-374118251043 : Int) * (718933513816275976838174474240000 : Int) = (-632856990678290967693408678528147 : Int) * 1307732443485794605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.hi) - (1 : Rat))) = N3.frac (-632856990678290967693408678528147) (718933513816275976838174474240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (1343601400719 : Int) * (4493334461351724855238590464 : Int) = (2582979313386354604174921875 : Int) * 261546488697158921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082P06AtanValue.hi) = N3.frac (2582979313386354604174921875) (4493334461351724855238590464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (718933513816275976838174474240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13564783279552376921474990080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-632856990678290967693408678528147 : Int) * 4493334461351724855238590464 + (2582979313386354604174921875 : Int) * 718933513816275976838174474240000) * (13564783279552376921474990080000 : Int) = (-4143024538424042094819267519399 : Int) * 718933513816275976838174474240000 * 4493334461351724855238590464 := rfl
  have hBridge77 : ((q11EdgeS003G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P06AtanValue.hi)) = N3.frac (-4143024538424042094819267519399) (13564783279552376921474990080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1437867027632551953676348948480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-335818387977 : Int) * 1437867027632551953676348948480000 ≤ (-439160601075870413238394996101623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 827256838508020964143945379479552 rfl
  have hInt80 : (-439160601075870413238394996101623 : Int) * 1099511627776 < ((-335818387977 : Int)+1) * 1437867027632551953676348948480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610610189124530989532403569000447 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P06AtanValue.lo))) = N3.frac (-335818387977) 1099511627776 := root129_rdn_cert (-335818387977 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13564783279552376921474990080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-335818387974 : Int)-1) * 13564783279552376921474990080000 < (-4143024538424042094819267519399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10983415941046561162316140773375 rfl
  have hInt84 : (-4143024538424042094819267519399 : Int) * 1099511627776 ≤ (-335818387974 : Int) * 13564783279552376921474990080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2581367338505815759158849306624 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P06AtanValue.hi))) = N3.frac (-335818387974) 1099511627776 := root129_rup_cert (-335818387974 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082P06.g.lo = N3.frac (-335818387977) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-335818387977 : Int) * 1099511627776 = (-335818387977 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P06AtanValue.lo))) = q11EdgeS003G034082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082P06.g.hi = N3.frac (-167909193987) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-335818387974 : Int) * 549755813888 = (-167909193987 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P06AtanValue.hi))) = q11EdgeS003G034082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082P06.l.lo = N3.frac (351275125689) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (351275125689 : Int) * 1099511627776 = (351275125689 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.lo) = q11EdgeS003G034082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082P06.l.hi = N3.frac (175637562845) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (175637562845 : Int) * 549755813888 = (175637562845 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P06LogValue.hi) = q11EdgeS003G034082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082P06.a.lo = N3.frac (1343601400717) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1343601400717 : Int) * 1099511627776 = (1343601400717 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G034082P06AtanValue.lo = q11EdgeS003G034082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082P06.a.hi = N3.frac (1343601400719) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1343601400719 : Int) * 1099511627776 = (1343601400719 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G034082P06AtanValue.hi = q11EdgeS003G034082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082P06_exact : edge (q11EdgeS003G034082X - pinnedEdge 6) q11EdgeS003G034082Y = q11EdgeS003G034082P06 := by
  rw [q11EdgeS003G034082P06U_exact]
  exact q11EdgeS003G034082P06AtU_exact

end Li2Lean.P0.Q11Data
end
