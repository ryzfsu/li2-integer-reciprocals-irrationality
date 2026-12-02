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
def q11EdgeS003G034082P04U : Rat := ((2018529254374087696579 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082P04LogArgument : Rat := ((4452903734368829794452941048863781968303241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082P04AtanArgument : Rat := ((2018529254374087696579 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082P04U_exact : q11EdgeS003G034082X - pinnedEdge 4 = q11EdgeS003G034082P04U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 32 - (24 : Int) * 1307732443485794605000) * (1307732443485794605000 : Int) = (2018529254374087696579 : Int) * 1307732443485794605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G034082X - pinnedEdge 4) = N3.frac (2018529254374087696579) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082P04U = N3.frac (2018529254374087696579) (1307732443485794605000) := rfl
  have hInt9 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2018529254374087696579 : Int) * 1307732443485794605000 = (2018529254374087696579 : Int) * 1307732443485794605000 := rfl
  have hBridge12 : (q11EdgeS003G034082X - pinnedEdge 4) = q11EdgeS003G034082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082P04LogArgument_exact : q11EdgeS003G034082P04U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082P04LogArgument := by
  have hBridge1 : q11EdgeS003G034082P04U = N3.frac (2018529254374087696579) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2018529254374087696579 : Int) * (2018529254374087696579 : Int) * (1710164143745326980421736428247106025000000 : Int) = (4074460350764010434352316048863781968303241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082P04U * q11EdgeS003G034082P04U) = N3.frac (4074460350764010434352316048863781968303241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04U ^ 2) = (q11EdgeS003G034082P04U * q11EdgeS003G034082P04U) := pow_two q11EdgeS003G034082P04U
  have hBridge8 : (q11EdgeS003G034082P04U ^ 2) = N3.frac (4074460350764010434352316048863781968303241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4074460350764010434352316048863781968303241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (4452903734368829794452941048863781968303241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082P04U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (4452903734368829794452941048863781968303241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082P04LogArgument = N3.frac (4452903734368829794452941048863781968303241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4452903734368829794452941048863781968303241 : Int) * 1710164143745326980421736428247106025000000 = (4452903734368829794452941048863781968303241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082P04U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082P04AtanArgument_exact : q11EdgeS003G034082P04U / q11EdgeS003G034082Y = q11EdgeS003G034082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G034082P04U = N3.frac (2018529254374087696579) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2018529254374087696579 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (2018529254374087696579 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082P04U / q11EdgeS003G034082Y) = N3.frac (2018529254374087696579) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082P04AtanArgument = N3.frac (2018529254374087696579) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2018529254374087696579 : Int) * 615177522025000000000 = (2018529254374087696579 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082P04U / q11EdgeS003G034082Y) = q11EdgeS003G034082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082P04LogK : Int := 1
def q11EdgeS003G034082P04LogDown : Rat := ((715723612147 : Rat) / 549755813888)
def q11EdgeS003G034082P04LogUp : Rat := ((1431447224295 : Rat) / 1099511627776)
def q11EdgeS003G034082P04LogY : Rat := ((165967798259 : Rat) / 1265479426035)
theorem q11EdgeS003G034082P04LogK_exact : logRed q11EdgeS003G034082P04LogArgument = q11EdgeS003G034082P04LogK := by
  have hBridge1 : q11EdgeS003G034082P04LogArgument = N3.frac (4452903734368829794452941048863781968303241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (43436778213798190799640228769021528330361 : Int) * 4452903734368829794452941048863781968303241 + (-113100132887580962211799660535111107216515 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082P04LogArgument.num = (4452903734368829794452941048863781968303241 : Int) ∧ q11EdgeS003G034082P04LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (43436778213798190799640228769021528330361) (-113100132887580962211799660535111107216515) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4452903734368829794452941048863781968303241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4452903734368829794452941048863781968303241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4452903734368829794452941048863781968303241 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (4452903734368829794452941048863781968303241 : Int) * 1 * (3420328287490653960843472856494212050000000 : Int) = (4452903734368829794452941048863781968303241 : Int) * 1710164143745326980421736428247106025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082P04LogArgument / pow2z (1 : Int)) = N3.frac (4452903734368829794452941048863781968303241) (3420328287490653960843472856494212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4452903734368829794452941048863781968303241 : Int) * 3 ≤ (4 : Int) * 3420328287490653960843472856494212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322601946856126460015068279385502295090277 rfl
  have hBridge42 : (q11EdgeS003G034082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3420328287490653960843472856494212050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3420328287490653960843472856494212049999999 rfl
  have hInt45 : (2 : Int) * 3420328287490653960843472856494212050000000 ≤ (4452903734368829794452941048863781968303241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6518054628125181461671877433602921804909723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G034082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G034082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4452903734368829794452941048863781968303241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G034082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G034082P04LogDown_exact : rdn (q11EdgeS003G034082P04LogArgument / pow2z q11EdgeS003G034082P04LogK) = q11EdgeS003G034082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P04LogArgument = N3.frac (4452903734368829794452941048863781968303241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420328287490653960843472856494212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4452903734368829794452941048863781968303241 : Int) * 1 * (3420328287490653960843472856494212050000000 : Int) = (4452903734368829794452941048863781968303241 : Int) * 1710164143745326980421736428247106025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P04LogArgument / pow2z q11EdgeS003G034082P04LogK) = N3.frac (4452903734368829794452941048863781968303241) (3420328287490653960843472856494212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3420328287490653960843472856494212050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1431447224294 : Int) * 3420328287490653960843472856494212050000000 ≤ (4452903734368829794452941048863781968303241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2954108538994524630814436411506205986422016 rfl
  have hInt18 : (4452903734368829794452941048863781968303241 : Int) * 1099511627776 < ((1431447224294 : Int)+1) * 3420328287490653960843472856494212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 466219748496129330029036444988006063577983 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082P04LogArgument / pow2z q11EdgeS003G034082P04LogK)) = N3.frac (1431447224294) 1099511627776 := root129_rdn_cert (1431447224294 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P04LogDown = N3.frac (715723612147) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1431447224294 : Int) * 549755813888 = (715723612147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082P04LogArgument / pow2z q11EdgeS003G034082P04LogK)) = q11EdgeS003G034082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P04LogUp_exact : rup (q11EdgeS003G034082P04LogArgument / pow2z q11EdgeS003G034082P04LogK) = q11EdgeS003G034082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G034082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P04LogArgument = N3.frac (4452903734368829794452941048863781968303241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420328287490653960843472856494212050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4452903734368829794452941048863781968303241 : Int) * 1 * (3420328287490653960843472856494212050000000 : Int) = (4452903734368829794452941048863781968303241 : Int) * 1710164143745326980421736428247106025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P04LogArgument / pow2z q11EdgeS003G034082P04LogK) = N3.frac (4452903734368829794452941048863781968303241) (3420328287490653960843472856494212050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3420328287490653960843472856494212050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1431447224295 : Int)-1) * 3420328287490653960843472856494212050000000 < (4452903734368829794452941048863781968303241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2954108538994524630814436411506205986422015 rfl
  have hInt18 : (4452903734368829794452941048863781968303241 : Int) * 1099511627776 ≤ (1431447224295 : Int) * 3420328287490653960843472856494212050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 466219748496129330029036444988006063577984 rfl
  have hBridge19 : (rup (q11EdgeS003G034082P04LogArgument / pow2z q11EdgeS003G034082P04LogK)) = N3.frac (1431447224295) 1099511627776 := root129_rup_cert (1431447224295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P04LogUp = N3.frac (1431447224295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1431447224295 : Int) * 1099511627776 = (1431447224295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082P04LogArgument / pow2z q11EdgeS003G034082P04LogK)) = q11EdgeS003G034082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P04LogY_exact : logCoordinate q11EdgeS003G034082P04LogDown = q11EdgeS003G034082P04LogY := by
  have hBridge1 : q11EdgeS003G034082P04LogDown = N3.frac (715723612147) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((715723612147 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (165967798259 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082P04LogDown - (1 : Rat)) = N3.frac (165967798259) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((715723612147 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1265479426035 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082P04LogDown + (1 : Rat)) = N3.frac (1265479426035) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165967798259 : Int) * 549755813888 * (1265479426035 : Int) = (165967798259 : Int) * 549755813888 * (1265479426035 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082P04LogDown - (1 : Rat)) / (q11EdgeS003G034082P04LogDown + (1 : Rat))) = N3.frac (165967798259) (1265479426035) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082P04LogDown = ((q11EdgeS003G034082P04LogDown - (1 : Rat)) / (q11EdgeS003G034082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082P04LogDown = N3.frac (165967798259) (1265479426035) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt23 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165967798259 : Int) * 1265479426035 = (165967798259 : Int) * 1265479426035 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082P04LogDown = q11EdgeS003G034082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082P04LogH0 : Rat := ((815737406801477190155577100597812086799557679834506697706556201483556984116082652583939149463391122397393788120489520196732 : Rat) / 811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125)
def q11EdgeS003G034082P04LogH1 : Rat := ((170578567607368409937796122062555531150272562044406170660790507227326621611152156315619118887628847 : Rat) / 506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125)
def q11EdgeS003G034082P04LogH2 : Rat := ((64036262099994675072267677269132634279072508044473834784014209792738476512 : Rat) / 316243245468353164272481276477279237319408582154573954019828579708058953125)
def q11EdgeS003G034082P04LogH3 : Rat := ((28593361433897311939782242359616418511387995090727 : Rat) / 197474526253030326386343042891708047984782358548125)
def q11EdgeS003G034082P04LogH4 : Rat := ((1984858638380784944990356 : Rat) / 17615819954896603394033475)
def q11EdgeS003G034082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P04LogP1 : Rat := ((27545310058940123431081 : Rat) / 1601438177717873035821225)
def q11EdgeS003G034082P04LogP2 : Rat := ((758744106243147946168717710291063511756828561 : Rat) / 2564604237052341901121338219372831792010160500625)
def q11EdgeS003G034082P04LogP3 : Rat := ((20899841661860916827657017550241595040221135783340281186898415904441 : Rat) / 4107055135952638497045211382821808276875436131877583818439332204000765625)
def q11EdgeS003G034082P04LogP4 : Rat := ((575692618758713378142160612248385613484966727666721602583629763225248097952264812745330721 : Rat) / 6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625)
def q11EdgeS003G034082P04LogP5 : Rat := ((15857631682351969210073861750740958457559482352146139453159898945600329879316201028887797267610538114488595539401 : Rat) / 10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625)
def q11EdgeS003G034082P04LogP6 : Rat := ((436803381490857289684385362615237920132115614827003859035541881215141346756903494658841180194365811516413422080382043431404540043522481 : Rat) / 16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625)
theorem q11EdgeS003G034082P04LogH6_exact : hsum (q11EdgeS003G034082P04LogY ^ 2) 6 0 = q11EdgeS003G034082P04LogH6 := by
  have hBridge1 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt2 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge6 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge8 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082P04LogH5_exact : hsum (q11EdgeS003G034082P04LogY ^ 2) 5 1 = q11EdgeS003G034082P04LogH5 := by
  have hBridge1 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt2 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge6 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge8 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27545310058940123431081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1601438177717873035821225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH6)) = q11EdgeS003G034082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 5 0 q11EdgeS003G034082P04LogH6 q11EdgeS003G034082P04LogH5 q11EdgeS003G034082P04LogH6_exact hBridge32
theorem q11EdgeS003G034082P04LogH4_exact : hsum (q11EdgeS003G034082P04LogY ^ 2) 4 2 = q11EdgeS003G034082P04LogH4 := by
  have hBridge1 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt2 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge6 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge8 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P04LogH4 = N3.frac (1984858638380784944990356) (17615819954896603394033475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17615819954896603394033475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27545310058940123431081 : Int) * (1 : Int) * (17615819954896603394033475 : Int) = (27545310058940123431081 : Int) * 1601438177717873035821225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH5) = N3.frac (27545310058940123431081) (17615819954896603394033475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17615819954896603394033475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17615819954896603394033475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17615819954896603394033475 + (27545310058940123431081 : Int) * 9) * (17615819954896603394033475 : Int) = (1984858638380784944990356 : Int) * 9 * 17615819954896603394033475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH5)) = N3.frac (1984858638380784944990356) (17615819954896603394033475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17615819954896603394033475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17615819954896603394033475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1984858638380784944990356 : Int) * 17615819954896603394033475 = (1984858638380784944990356 : Int) * 17615819954896603394033475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH5)) = q11EdgeS003G034082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 4 1 q11EdgeS003G034082P04LogH5 q11EdgeS003G034082P04LogH4 q11EdgeS003G034082P04LogH5_exact hBridge32
theorem q11EdgeS003G034082P04LogH3_exact : hsum (q11EdgeS003G034082P04LogY ^ 2) 3 3 = q11EdgeS003G034082P04LogH3 := by
  have hBridge1 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt2 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge6 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge8 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P04LogH3 = N3.frac (28593361433897311939782242359616418511387995090727) (197474526253030326386343042891708047984782358548125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P04LogH4 = N3.frac (1984858638380784944990356) (17615819954896603394033475) := rfl
  have hInt19 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17615819954896603394033475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28210646607575760912334720413101149712111765506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27545310058940123431081 : Int) * (1984858638380784944990356 : Int) * (28210646607575760912334720413101149712111765506875 : Int) = (54673546617364432492503135216466971325175654836 : Int) * 1601438177717873035821225 * 17615819954896603394033475 := rfl
  have hBridge23 : ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH4) = N3.frac (54673546617364432492503135216466971325175654836) (28210646607575760912334720413101149712111765506875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28210646607575760912334720413101149712111765506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (197474526253030326386343042891708047984782358548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28210646607575760912334720413101149712111765506875 + (54673546617364432492503135216466971325175654836 : Int) * 7) * (197474526253030326386343042891708047984782358548125 : Int) = (28593361433897311939782242359616418511387995090727 : Int) * 7 * 28210646607575760912334720413101149712111765506875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH4)) = N3.frac (28593361433897311939782242359616418511387995090727) (197474526253030326386343042891708047984782358548125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197474526253030326386343042891708047984782358548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197474526253030326386343042891708047984782358548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28593361433897311939782242359616418511387995090727 : Int) * 197474526253030326386343042891708047984782358548125 = (28593361433897311939782242359616418511387995090727 : Int) * 197474526253030326386343042891708047984782358548125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH4)) = q11EdgeS003G034082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 3 2 q11EdgeS003G034082P04LogH4 q11EdgeS003G034082P04LogH3 q11EdgeS003G034082P04LogH4_exact hBridge32
theorem q11EdgeS003G034082P04LogH2_exact : hsum (q11EdgeS003G034082P04LogY ^ 2) 2 4 = q11EdgeS003G034082P04LogH2 := by
  have hBridge1 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt2 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge6 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge8 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P04LogH2 = N3.frac (64036262099994675072267677269132634279072508044473834784014209792738476512) (316243245468353164272481276477279237319408582154573954019828579708058953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P04LogH3 = N3.frac (28593361433897311939782242359616418511387995090727) (197474526253030326386343042891708047984782358548125) := rfl
  have hInt19 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197474526253030326386343042891708047984782358548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (316243245468353164272481276477279237319408582154573954019828579708058953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27545310058940123431081 : Int) * (28593361433897311939782242359616418511387995090727 : Int) * (316243245468353164272481276477279237319408582154573954019828579708058953125 : Int) = (787613006324042217771421973676786815190791613559043980048493851126685887 : Int) * 1601438177717873035821225 * 197474526253030326386343042891708047984782358548125 := rfl
  have hBridge23 : ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH3) = N3.frac (787613006324042217771421973676786815190791613559043980048493851126685887) (316243245468353164272481276477279237319408582154573954019828579708058953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (316243245468353164272481276477279237319408582154573954019828579708058953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (316243245468353164272481276477279237319408582154573954019828579708058953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 316243245468353164272481276477279237319408582154573954019828579708058953125 + (787613006324042217771421973676786815190791613559043980048493851126685887 : Int) * 5) * (316243245468353164272481276477279237319408582154573954019828579708058953125 : Int) = (64036262099994675072267677269132634279072508044473834784014209792738476512 : Int) * 5 * 316243245468353164272481276477279237319408582154573954019828579708058953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH3)) = N3.frac (64036262099994675072267677269132634279072508044473834784014209792738476512) (316243245468353164272481276477279237319408582154573954019828579708058953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (316243245468353164272481276477279237319408582154573954019828579708058953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (316243245468353164272481276477279237319408582154573954019828579708058953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64036262099994675072267677269132634279072508044473834784014209792738476512 : Int) * 316243245468353164272481276477279237319408582154573954019828579708058953125 = (64036262099994675072267677269132634279072508044473834784014209792738476512 : Int) * 316243245468353164272481276477279237319408582154573954019828579708058953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH3)) = q11EdgeS003G034082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 2 3 q11EdgeS003G034082P04LogH3 q11EdgeS003G034082P04LogH2 q11EdgeS003G034082P04LogH3_exact hBridge32
theorem q11EdgeS003G034082P04LogH1_exact : hsum (q11EdgeS003G034082P04LogY ^ 2) 1 5 = q11EdgeS003G034082P04LogH1 := by
  have hBridge1 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt2 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge6 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge8 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P04LogH1 = N3.frac (170578567607368409937796122062555531150272562044406170660790507227326621611152156315619118887628847) (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P04LogH2 = N3.frac (64036262099994675072267677269132634279072508044473834784014209792738476512) (316243245468353164272481276477279237319408582154573954019828579708058953125) := rfl
  have hInt19 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (316243245468353164272481276477279237319408582154573954019828579708058953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27545310058940123431081 : Int) * (64036262099994675072267677269132634279072508044473834784014209792738476512 : Int) * (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 : Int) = (1763898694559909515453625923790507154328882899140040633731087585917318215910198604113386169269472 : Int) * 1601438177717873035821225 * 316243245468353164272481276477279237319408582154573954019828579708058953125 := rfl
  have hBridge23 : ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH2) = N3.frac (1763898694559909515453625923790507154328882899140040633731087585917318215910198604113386169269472) (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 + (1763898694559909515453625923790507154328882899140040633731087585917318215910198604113386169269472 : Int) * 3) * (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 : Int) = (170578567607368409937796122062555531150272562044406170660790507227326621611152156315619118887628847 : Int) * 3 * 506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH2)) = N3.frac (170578567607368409937796122062555531150272562044406170660790507227326621611152156315619118887628847) (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170578567607368409937796122062555531150272562044406170660790507227326621611152156315619118887628847 : Int) * 506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 = (170578567607368409937796122062555531150272562044406170660790507227326621611152156315619118887628847 : Int) * 506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH2)) = q11EdgeS003G034082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 1 4 q11EdgeS003G034082P04LogH2 q11EdgeS003G034082P04LogH1 q11EdgeS003G034082P04LogH2_exact hBridge32
theorem q11EdgeS003G034082P04LogH0_exact : hsum (q11EdgeS003G034082P04LogY ^ 2) 0 6 = q11EdgeS003G034082P04LogH0 := by
  have hBridge1 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt2 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge6 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge8 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P04LogH0 = N3.frac (815737406801477190155577100597812086799557679834506697706556201483556984116082652583939149463391122397393788120489520196732) (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P04LogH1 = N3.frac (170578567607368409937796122062555531150272562044406170660790507227326621611152156315619118887628847) (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125) := rfl
  have hInt19 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27545310058940123431081 : Int) * (170578567607368409937796122062555531150272562044406170660790507227326621611152156315619118887628847 : Int) * (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 : Int) = (4698639534154842965418964189811038805434041101183298950977456846004592491367138287881140107401492140639442809726111993607 : Int) * 1601438177717873035821225 * 506444006738425501267027488416295071987831037435798390081178258924227910185725873134517198155078125 := rfl
  have hBridge23 : ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH1) = N3.frac (4698639534154842965418964189811038805434041101183298950977456846004592491367138287881140107401492140639442809726111993607) (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 + (4698639534154842965418964189811038805434041101183298950977456846004592491367138287881140107401492140639442809726111993607 : Int) * 1) * (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 : Int) = (815737406801477190155577100597812086799557679834506697706556201483556984116082652583939149463391122397393788120489520196732 : Int) * 1 * 811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH1)) = N3.frac (815737406801477190155577100597812086799557679834506697706556201483556984116082652583939149463391122397393788120489520196732) (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (815737406801477190155577100597812086799557679834506697706556201483556984116082652583939149463391122397393788120489520196732 : Int) * 811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 = (815737406801477190155577100597812086799557679834506697706556201483556984116082652583939149463391122397393788120489520196732 : Int) * 811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P04LogY ^ 2) * q11EdgeS003G034082P04LogH1)) = q11EdgeS003G034082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 0 5 q11EdgeS003G034082P04LogH1 q11EdgeS003G034082P04LogH0 q11EdgeS003G034082P04LogH1_exact hBridge32
theorem q11EdgeS003G034082P04LogP0_exact : (q11EdgeS003G034082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P04LogP0 := by
  have hBridge1 : q11EdgeS003G034082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082P04LogP1_exact : (q11EdgeS003G034082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P04LogP1 := by
  have hBridge1 : q11EdgeS003G034082P04LogP1 = N3.frac (27545310058940123431081) (1601438177717873035821225) := rfl
  have hBridge2 : q11EdgeS003G034082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt4 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge8 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge10 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27545310058940123431081 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1 * 1601438177717873035821225 := rfl
  have hBridge15 : (q11EdgeS003G034082P04LogP0 * (q11EdgeS003G034082P04LogY ^ 2)) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27545310058940123431081 : Int) * 1601438177717873035821225 = (27545310058940123431081 : Int) * 1601438177717873035821225 := rfl
  have hBridge19 : (q11EdgeS003G034082P04LogP0 * (q11EdgeS003G034082P04LogY ^ 2)) = q11EdgeS003G034082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 0 q11EdgeS003G034082P04LogP0 q11EdgeS003G034082P04LogP1 q11EdgeS003G034082P04LogP0_exact hBridge19
theorem q11EdgeS003G034082P04LogP2_exact : (q11EdgeS003G034082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P04LogP2 := by
  have hBridge1 : q11EdgeS003G034082P04LogP2 = N3.frac (758744106243147946168717710291063511756828561) (2564604237052341901121338219372831792010160500625) := rfl
  have hBridge2 : q11EdgeS003G034082P04LogP1 = N3.frac (27545310058940123431081) (1601438177717873035821225) := rfl
  have hBridge3 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt4 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge8 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge10 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge9.trans hBridge8
  have hInt11 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2564604237052341901121338219372831792010160500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27545310058940123431081 : Int) * (27545310058940123431081 : Int) * (2564604237052341901121338219372831792010160500625 : Int) = (758744106243147946168717710291063511756828561 : Int) * 1601438177717873035821225 * 1601438177717873035821225 := rfl
  have hBridge15 : (q11EdgeS003G034082P04LogP1 * (q11EdgeS003G034082P04LogY ^ 2)) = N3.frac (758744106243147946168717710291063511756828561) (2564604237052341901121338219372831792010160500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2564604237052341901121338219372831792010160500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2564604237052341901121338219372831792010160500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (758744106243147946168717710291063511756828561 : Int) * 2564604237052341901121338219372831792010160500625 = (758744106243147946168717710291063511756828561 : Int) * 2564604237052341901121338219372831792010160500625 := rfl
  have hBridge19 : (q11EdgeS003G034082P04LogP1 * (q11EdgeS003G034082P04LogY ^ 2)) = q11EdgeS003G034082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 1 q11EdgeS003G034082P04LogP1 q11EdgeS003G034082P04LogP2 q11EdgeS003G034082P04LogP1_exact hBridge19
theorem q11EdgeS003G034082P04LogP3_exact : (q11EdgeS003G034082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P04LogP3 := by
  have hBridge1 : q11EdgeS003G034082P04LogP3 = N3.frac (20899841661860916827657017550241595040221135783340281186898415904441) (4107055135952638497045211382821808276875436131877583818439332204000765625) := rfl
  have hBridge2 : q11EdgeS003G034082P04LogP2 = N3.frac (758744106243147946168717710291063511756828561) (2564604237052341901121338219372831792010160500625) := rfl
  have hBridge3 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt4 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge8 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge10 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge9.trans hBridge8
  have hInt11 : (2564604237052341901121338219372831792010160500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4107055135952638497045211382821808276875436131877583818439332204000765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (758744106243147946168717710291063511756828561 : Int) * (27545310058940123431081 : Int) * (4107055135952638497045211382821808276875436131877583818439332204000765625 : Int) = (20899841661860916827657017550241595040221135783340281186898415904441 : Int) * 2564604237052341901121338219372831792010160500625 * 1601438177717873035821225 := rfl
  have hBridge15 : (q11EdgeS003G034082P04LogP2 * (q11EdgeS003G034082P04LogY ^ 2)) = N3.frac (20899841661860916827657017550241595040221135783340281186898415904441) (4107055135952638497045211382821808276875436131877583818439332204000765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4107055135952638497045211382821808276875436131877583818439332204000765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4107055135952638497045211382821808276875436131877583818439332204000765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20899841661860916827657017550241595040221135783340281186898415904441 : Int) * 4107055135952638497045211382821808276875436131877583818439332204000765625 = (20899841661860916827657017550241595040221135783340281186898415904441 : Int) * 4107055135952638497045211382821808276875436131877583818439332204000765625 := rfl
  have hBridge19 : (q11EdgeS003G034082P04LogP2 * (q11EdgeS003G034082P04LogY ^ 2)) = q11EdgeS003G034082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 2 q11EdgeS003G034082P04LogP2 q11EdgeS003G034082P04LogP3 q11EdgeS003G034082P04LogP2_exact hBridge19
theorem q11EdgeS003G034082P04LogP4_exact : (q11EdgeS003G034082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P04LogP4 := by
  have hBridge1 : q11EdgeS003G034082P04LogP4 = N3.frac (575692618758713378142160612248385613484966727666721602583629763225248097952264812745330721) (6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625) := rfl
  have hBridge2 : q11EdgeS003G034082P04LogP3 = N3.frac (20899841661860916827657017550241595040221135783340281186898415904441) (4107055135952638497045211382821808276875436131877583818439332204000765625) := rfl
  have hBridge3 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt4 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge8 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge10 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge9.trans hBridge8
  have hInt11 : (4107055135952638497045211382821808276875436131877583818439332204000765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20899841661860916827657017550241595040221135783340281186898415904441 : Int) * (27545310058940123431081 : Int) * (6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625 : Int) = (575692618758713378142160612248385613484966727666721602583629763225248097952264812745330721 : Int) * 4107055135952638497045211382821808276875436131877583818439332204000765625 * 1601438177717873035821225 := rfl
  have hBridge15 : (q11EdgeS003G034082P04LogP3 * (q11EdgeS003G034082P04LogY ^ 2)) = N3.frac (575692618758713378142160612248385613484966727666721602583629763225248097952264812745330721) (6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (575692618758713378142160612248385613484966727666721602583629763225248097952264812745330721 : Int) * 6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625 = (575692618758713378142160612248385613484966727666721602583629763225248097952264812745330721 : Int) * 6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625 := rfl
  have hBridge19 : (q11EdgeS003G034082P04LogP3 * (q11EdgeS003G034082P04LogY ^ 2)) = q11EdgeS003G034082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 3 q11EdgeS003G034082P04LogP3 q11EdgeS003G034082P04LogP4 q11EdgeS003G034082P04LogP3_exact hBridge19
theorem q11EdgeS003G034082P04LogP5_exact : (q11EdgeS003G034082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P04LogP5 := by
  have hBridge1 : q11EdgeS003G034082P04LogP5 = N3.frac (15857631682351969210073861750740958457559482352146139453159898945600329879316201028887797267610538114488595539401) (10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625) := rfl
  have hBridge2 : q11EdgeS003G034082P04LogP4 = N3.frac (575692618758713378142160612248385613484966727666721602583629763225248097952264812745330721) (6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625) := rfl
  have hBridge3 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt4 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge8 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge10 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge9.trans hBridge8
  have hInt11 : (6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (575692618758713378142160612248385613484966727666721602583629763225248097952264812745330721 : Int) * (27545310058940123431081 : Int) * (10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625 : Int) = (15857631682351969210073861750740958457559482352146139453159898945600329879316201028887797267610538114488595539401 : Int) * 6577194892706824691779577771640195740101701784880498572482834531483479353061374975772950625390625 * 1601438177717873035821225 := rfl
  have hBridge15 : (q11EdgeS003G034082P04LogP4 * (q11EdgeS003G034082P04LogY ^ 2)) = N3.frac (15857631682351969210073861750740958457559482352146139453159898945600329879316201028887797267610538114488595539401) (10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15857631682351969210073861750740958457559482352146139453159898945600329879316201028887797267610538114488595539401 : Int) * 10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625 = (15857631682351969210073861750740958457559482352146139453159898945600329879316201028887797267610538114488595539401 : Int) * 10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625 := rfl
  have hBridge19 : (q11EdgeS003G034082P04LogP4 * (q11EdgeS003G034082P04LogY ^ 2)) = q11EdgeS003G034082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 4 q11EdgeS003G034082P04LogP4 q11EdgeS003G034082P04LogP5 q11EdgeS003G034082P04LogP4_exact hBridge19
theorem q11EdgeS003G034082P04LogP6_exact : (q11EdgeS003G034082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P04LogP6 := by
  have hBridge1 : q11EdgeS003G034082P04LogP6 = N3.frac (436803381490857289684385362615237920132115614827003859035541881215141346756903494658841180194365811516413422080382043431404540043522481) (16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625) := rfl
  have hBridge2 : q11EdgeS003G034082P04LogP5 = N3.frac (15857631682351969210073861750740958457559482352146139453159898945600329879316201028887797267610538114488595539401) (10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625) := rfl
  have hBridge3 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hInt4 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge8 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge10 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge9.trans hBridge8
  have hInt11 : (10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15857631682351969210073861750740958457559482352146139453159898945600329879316201028887797267610538114488595539401 : Int) * (27545310058940123431081 : Int) * (16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625 : Int) = (436803381490857289684385362615237920132115614827003859035541881215141346756903494658841180194365811516413422080382043431404540043522481 : Int) * 10532971003471718794677378394909104519404203100432771412410113566721459631489811873974779342285579613724082406633291015625 * 1601438177717873035821225 := rfl
  have hBridge15 : (q11EdgeS003G034082P04LogP5 * (q11EdgeS003G034082P04LogY ^ 2)) = N3.frac (436803381490857289684385362615237920132115614827003859035541881215141346756903494658841180194365811516413422080382043431404540043522481) (16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436803381490857289684385362615237920132115614827003859035541881215141346756903494658841180194365811516413422080382043431404540043522481 : Int) * 16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625 = (436803381490857289684385362615237920132115614827003859035541881215141346756903494658841180194365811516413422080382043431404540043522481 : Int) * 16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625 := rfl
  have hBridge19 : (q11EdgeS003G034082P04LogP5 * (q11EdgeS003G034082P04LogY ^ 2)) = q11EdgeS003G034082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04LogY ^ 2) 5 q11EdgeS003G034082P04LogP5 q11EdgeS003G034082P04LogP6 q11EdgeS003G034082P04LogP5_exact hBridge19
def q11EdgeS003G034082P04LogPositive : QI := ⟨((526098200285 : Rat) / 549755813888), ((1052196400587 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082P04LogPositive_exact : logPos q11EdgeS003G034082P04LogArgument q11EdgeS003G034082P04LogK = q11EdgeS003G034082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082P04LogArgument q11EdgeS003G034082P04LogK q11EdgeS003G034082P04LogDown q11EdgeS003G034082P04LogUp q11EdgeS003G034082P04LogY q11EdgeS003G034082P04LogH0 q11EdgeS003G034082P04LogP6 q11EdgeS003G034082P04LogPositive
    q11EdgeS003G034082P04LogDown_exact q11EdgeS003G034082P04LogUp_exact q11EdgeS003G034082P04LogY_exact q11EdgeS003G034082P04LogH0_exact q11EdgeS003G034082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P04LogDown = N3.frac (715723612147) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G034082P04LogUp = N3.frac (1431447224295) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P04LogY = N3.frac (165967798259) (1265479426035) := rfl
  have hBridge7 : q11EdgeS003G034082P04LogH0 = N3.frac (815737406801477190155577100597812086799557679834506697706556201483556984116082652583939149463391122397393788120489520196732) (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125) := rfl
  have hBridge8 : q11EdgeS003G034082P04LogP6 = N3.frac (436803381490857289684385362615237920132115614827003859035541881215141346756903494658841180194365811516413422080382043431404540043522481) (16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (715723612147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715723612146 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1265479426035 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265479426034 rfl
  have hInt15 : (0 : Int) * 1265479426035 ≤ (165967798259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165967798259 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G034082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165967798259 : Int) * (815737406801477190155577100597812086799557679834506697706556201483556984116082652583939149463391122397393788120489520196732 : Int) * (1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375 : Int) = (135386141364347380758931001055737824718740785977207520111746017629468342045508473121420797821672145908062228654161195472334922567089588 : Int) * 1265479426035 * 811038767267322347190158136408001047994123638733323398755578744637552391624715514296058009355989630256754345310763408203125 := rfl
  have hBridge21 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogH0) = N3.frac (135386141364347380758931001055737824718740785977207520111746017629468342045508473121420797821672145908062228654161195472334922567089588) (1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (135386141364347380758931001055737824718740785977207520111746017629468342045508473121420797821672145908062228654161195472334922567089588 : Int) * (1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375 : Int) = (270772282728694761517862002111475649437481571954415040223492035258936684091016946242841595643344291816124457308322390944669845134179176 : Int) * 1 * 1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogH0)) = N3.frac (270772282728694761517862002111475649437481571954415040223492035258936684091016946242841595643344291816124457308322390944669845134179176) (1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21345982801861780769254967453283586703045469249024373933961443586409425560978541221672807960529619372822563825406477007875178427443249823267864255379638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165967798259 : Int) * (436803381490857289684385362615237920132115614827003859035541881215141346756903494658841180194365811516413422080382043431404540043522481 : Int) * (21345982801861780769254967453283586703045469249024373933961443586409425560978541221672807960529619372822563825406477007875178427443249823267864255379638671875 : Int) = (72495295498123617307297591644938367767773718988471925661825289252259920814719323117070637025219971414202921703076663065869524806960026206339160579 : Int) * 1265479426035 * 16867901889754945888083955580010076163612885622130946392159567565094369773025640860649527881306610746097449749683300079693482843437375586181640625 := rfl
  have hBridge31 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) = N3.frac (72495295498123617307297591644938367767773718988471925661825289252259920814719323117070637025219971414202921703076663065869524806960026206339160579) (21345982801861780769254967453283586703045469249024373933961443586409425560978541221672807960529619372822563825406477007875178427443249823267864255379638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1265479426035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (165967798259 : Int) * (165967798259 : Int) * (1601438177717873035821225 : Int) = (27545310058940123431081 : Int) * 1265479426035 * 1265479426035 := rfl
  have hBridge36 : (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) = N3.frac (27545310058940123431081) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G034082P04LogY ^ 2) = (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogY) := pow_two q11EdgeS003G034082P04LogY
  have hBridge38 : (q11EdgeS003G034082P04LogY ^ 2) = N3.frac (27545310058940123431081) (1601438177717873035821225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1601438177717873035821225 - (27545310058940123431081 : Int) * 1) * (1601438177717873035821225 : Int) = (1573892867658932912390144 : Int) * 1 * 1601438177717873035821225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2)) = N3.frac (1573892867658932912390144) (1601438177717873035821225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (21345982801861780769254967453283586703045469249024373933961443586409425560978541221672807960529619372822563825406477007875178427443249823267864255379638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1601438177717873035821225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20978824254643936487388788557656281977273640008109349369055457633533980128099578295046331367761620915951953457803694609954809582773291965502350950400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1573892867658932912390144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (72495295498123617307297591644938367767773718988471925661825289252259920814719323117070637025219971414202921703076663065869524806960026206339160579 : Int) * 1601438177717873035821225 * (20978824254643936487388788557656281977273640008109349369055457633533980128099578295046331367761620915951953457803694609954809582773291965502350950400000000000 : Int) = (72495295498123617307297591644938367767773718988471925661825289252259920814719323117070637025219971414202921703076663065869524806960026206339160579 : Int) * 21345982801861780769254967453283586703045469249024373933961443586409425560978541221672807960529619372822563825406477007875178427443249823267864255379638671875 * (1573892867658932912390144 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) / ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2))) = N3.frac (72495295498123617307297591644938367767773718988471925661825289252259920814719323117070637025219971414202921703076663065869524806960026206339160579) (20978824254643936487388788557656281977273640008109349369055457633533980128099578295046331367761620915951953457803694609954809582773291965502350950400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (20978824254643936487388788557656281977273640008109349369055457633533980128099578295046331367761620915951953457803694609954809582773291965502350950400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10489412127321968243694394278828140988636820004054674684527728816766990064049789147523165683880810457975976728901847304977404791386645982751175475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (72495295498123617307297591644938367767773718988471925661825289252259920814719323117070637025219971414202921703076663065869524806960026206339160579 : Int) * (10489412127321968243694394278828140988636820004054674684527728816766990064049789147523165683880810457975976728901847304977404791386645982751175475200000000000 : Int) = (72495295498123617307297591644938367767773718988471925661825289252259920814719323117070637025219971414202921703076663065869524806960026206339160579 : Int) * 1 * 20978824254643936487388788557656281977273640008109349369055457633533980128099578295046331367761620915951953457803694609954809582773291965502350950400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) / ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2)))) = N3.frac (72495295498123617307297591644938367767773718988471925661825289252259920814719323117070637025219971414202921703076663065869524806960026206339160579) (10489412127321968243694394278828140988636820004054674684527728816766990064049789147523165683880810457975976728901847304977404791386645982751175475200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G034082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G034082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G034082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1431447224295 : Int) * 549755813888 - (715723612147 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G034082P04LogUp - q11EdgeS003G034082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1431447224294 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (715723612147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1431447224294 : Int) = (1 : Int) * 1099511627776 * (715723612147 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G034082P04LogUp - q11EdgeS003G034082P04LogDown) / q11EdgeS003G034082P04LogDown) = N3.frac (1) (1431447224294) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10489412127321968243694394278828140988636820004054674684527728816766990064049789147523165683880810457975976728901847304977404791386645982751175475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (269228244601263851588156119823255618708345046770736650236211706297019411643944588119761252552940801754716736041814080827753389645590580223946837196800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((270772282728694761517862002111475649437481571954415040223492035258936684091016946242841595643344291816124457308322390944669845134179176 : Int) * 10489412127321968243694394278828140988636820004054674684527728816766990064049789147523165683880810457975976728901847304977404791386645982751175475200000000000 - (72495295498123617307297591644938367767773718988471925661825289252259920814719323117070637025219971414202921703076663065869524806960026206339160579 : Int) * 1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375) * (269228244601263851588156119823255618708345046770736650236211706297019411643944588119761252552940801754716736041814080827753389645590580223946837196800000000000 : Int) = (71027760755876079119910731297880145413935641859912396361574094615512981600927970423007420756846294343273907076613492249471678331101203168606122532615580285363 : Int) * 1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375 * 10489412127321968243694394278828140988636820004054674684527728816766990064049789147523165683880810457975976728901847304977404791386645982751175475200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) / ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2))))) = N3.frac (71027760755876079119910731297880145413935641859912396361574094615512981600927970423007420756846294343273907076613492249471678331101203168606122532615580285363) (269228244601263851588156119823255618708345046770736650236211706297019411643944588119761252552940801754716736041814080827753389645590580223946837196800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G034082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (269228244601263851588156119823255618708345046770736650236211706297019411643944588119761252552940801754716736041814080827753389645590580223946837196800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2629182076184217300665587107648980651448682097370475099963004944306830191835396368357043481962312517135905625408340633083529195757720509999480832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((71027760755876079119910731297880145413935641859912396361574094615512981600927970423007420756846294343273907076613492249471678331101203168606122532615580285363 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 269228244601263851588156119823255618708345046770736650236211706297019411643944588119761252552940801754716736041814080827753389645590580223946837196800000000000) * (2629182076184217300665587107648980651448682097370475099963004944306830191835396368357043481962312517135905625408340633083529195757720509999480832000000000000000000000 : Int) = (2516040619417435888781544085155264856520656721347115752827051201131034171949115112424856252600657701166199050533498083609794017953782544252631080260694123207848641819 : Int) * 269228244601263851588156119823255618708345046770736650236211706297019411643944588119761252552940801754716736041814080827753389645590580223946837196800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) / ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2))))) + ((q11EdgeS003G034082P04LogK : Rat) * L2.lo)) = N3.frac (2516040619417435888781544085155264856520656721347115752827051201131034171949115112424856252600657701166199050533498083609794017953782544252631080260694123207848641819) (2629182076184217300665587107648980651448682097370475099963004944306830191835396368357043481962312517135905625408340633083529195757720509999480832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10489412127321968243694394278828140988636820004054674684527728816766990064049789147523165683880810457975976728901847304977404791386645982751175475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((270772282728694761517862002111475649437481571954415040223492035258936684091016946242841595643344291816124457308322390944669845134179176 : Int) * 10489412127321968243694394278828140988636820004054674684527728816766990064049789147523165683880810457975976728901847304977404791386645982751175475200000000000 + (72495295498123617307297591644938367767773718988471925661825289252259920814719323117070637025219971414202921703076663065869524806960026206339160579 : Int) * 1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375) * (161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000 : Int) = (42616656455758502573288646191792853071025486843194868361789392079692007869526387814897807606113552226341119365525545338137768221089503265218042326724594317051 : Int) * 1026352873693585029333530313462482402797282070397071789085245223018175634660486530151535326742882417286729358585857071520571035693359375 * 10489412127321968243694394278828140988636820004054674684527728816766990064049789147523165683880810457975976728901847304977404791386645982751175475200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) / ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2))))) = N3.frac (42616656455758502573288646191792853071025486843194868361789392079692007869526387814897807606113552226341119365525545338137768221089503265218042326724594317051) (161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1431447224294 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((42616656455758502573288646191792853071025486843194868361789392079692007869526387814897807606113552226341119365525545338137768221089503265218042326724594317051 : Int) * 1431447224294 + (1 : Int) * 161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000) * (161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000 : Int) = (42616656455871351265171387092298010533362664198535407892286482462240112522044872058467748949101055897446382832610855485975958632105469616310466703044594317051 : Int) * 161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000 * 1431447224294 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) / ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2))))) + ((q11EdgeS003G034082P04LogUp - q11EdgeS003G034082P04LogDown) / q11EdgeS003G034082P04LogDown)) = N3.frac (42616656455871351265171387092298010533362664198535407892286482462240112522044872058467748949101055897446382832610855485975958632105469616310466703044594317051) (161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G034082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7887546228552651901996761322946941954346046292111425299889014832920490575506189105071130445886937551407716876225021899250587587273161529998442496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((42616656455871351265171387092298010533362664198535407892286482462240112522044872058467748949101055897446382832610855485975958632105469616310466703044594317051 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000) * (7887546228552651901996761322946941954346046292111425299889014832920490575506189105071130445886937551407716876225021899250587587273161529998442496000000000000000000000 : Int) = (7548121858366843984381081731067878631864420005568784926770559497972925052548019987100814272547073008008064697409797210660719049714366976685795839281232784368056086703 : Int) * 161536946760758310952893671893953371225007028062441990141727023778211646986366752871856751531764481052830041625088448496652033787354348134368102318080000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) / ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2))))) + ((q11EdgeS003G034082P04LogUp - q11EdgeS003G034082P04LogDown) / q11EdgeS003G034082P04LogDown)) + ((q11EdgeS003G034082P04LogK : Rat) * L2.hi)) = N3.frac (7548121858366843984381081731067878631864420005568784926770559497972925052548019987100814272547073008008064697409797210660719049714366976685795839281232784368056086703) (7887546228552651901996761322946941954346046292111425299889014832920490575506189105071130445886937551407716876225021899250587587273161529998442496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2629182076184217300665587107648980651448682097370475099963004944306830191835396368357043481962312517135905625408340633083529195757720509999480832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1052196400570 : Int) * 2629182076184217300665587107648980651448682097370475099963004944306830191835396368357043481962312517135905625408340633083529195757720509999480832000000000000000000000 ≤ (2516040619417435888781544085155264856520656721347115752827051201131034171949115112424856252600657701166199050533498083609794017953782544252631080260694123207848641819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2007282907264614401715463605557300533470326941677997400919313154645175200523944452035631373581347001041408538216686767650379558026728429136223599898758945439475564544 rfl
  have hInt114 : (2516040619417435888781544085155264856520656721347115752827051201131034171949115112424856252600657701166199050533498083609794017953782544252631080260694123207848641819 : Int) * 1099511627776 < ((1052196400570 : Int)+1) * 2629182076184217300665587107648980651448682097370475099963004944306830191835396368357043481962312517135905625408340633083529195757720509999480832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 621899168919602898950123502091680117978355155692477699043691789661654991311451916321412108380965516094497087191653865433149637730992080863257232101241054560524435455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) / ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2))))) + ((q11EdgeS003G034082P04LogK : Rat) * L2.lo))) = N3.frac (1052196400570) 1099511627776 := root129_rdn_cert (1052196400570 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7887546228552651901996761322946941954346046292111425299889014832920490575506189105071130445886937551407716876225021899250587587273161529998442496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1052196400587 : Int)-1) * 7887546228552651901996761322946941954346046292111425299889014832920490575506189105071130445886937551407716876225021899250587587273161529998442496000000000000000000000 < (7548121858366843984381081731067878631864420005568784926770559497972925052548019987100814272547073008008064697409797210660719049714366976685795839281232784368056086703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5755122548677603792027254649674054021300472978513800009963835030175961101306809158972612713499864276431300243137792639704797764293368468814637932498155387680119062527 rfl
  have hInt118 : (7548121858366843984381081731067878631864420005568784926770559497972925052548019987100814272547073008008064697409797210660719049714366976685795839281232784368056086703 : Int) * 1099511627776 ≤ (1052196400587 : Int) * 7887546228552651901996761322946941954346046292111425299889014832920490575506189105071130445886937551407716876225021899250587587273161529998442496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2132423679875048109969506673272887933045573313597625289925179802744529474199379946098517732387073274976416633087229259545789822979793061183804563501844612319880937472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) / ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2))))) + ((q11EdgeS003G034082P04LogUp - q11EdgeS003G034082P04LogDown) / q11EdgeS003G034082P04LogDown)) + ((q11EdgeS003G034082P04LogK : Rat) * L2.hi))) = N3.frac (1052196400587) 1099511627776 := root129_rup_cert (1052196400587 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G034082P04LogPositive.lo = N3.frac (526098200285) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G034082P04LogPositive.hi = N3.frac (1052196400587) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1052196400570 : Int) * 549755813888 = (526098200285 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) / ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2))))) + ((q11EdgeS003G034082P04LogK : Rat) * L2.lo))) = q11EdgeS003G034082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1052196400587 : Int) * 1099511627776 = (1052196400587 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P04LogY * q11EdgeS003G034082P04LogP6) / ((1 : Rat) - (q11EdgeS003G034082P04LogY ^ 2))))) + ((q11EdgeS003G034082P04LogUp - q11EdgeS003G034082P04LogDown) / q11EdgeS003G034082P04LogDown)) + ((q11EdgeS003G034082P04LogK : Rat) * L2.hi))) = q11EdgeS003G034082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G034082P04LogValue : QI := ⟨((526098200285 : Rat) / 549755813888), ((1052196400587 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082P04LogValue_exact : logI q11EdgeS003G034082P04LogArgument = q11EdgeS003G034082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082P04LogArgument q11EdgeS003G034082P04LogK q11EdgeS003G034082P04LogPositive q11EdgeS003G034082P04LogValue q11EdgeS003G034082P04LogK_exact q11EdgeS003G034082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P04LogArgument = N3.frac (4452903734368829794452941048863781968303241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (4452903734368829794452941048863781968303241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4452903734368829794452941048863781968303240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P04LogPositive.lo = N3.frac (526098200285) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G034082P04LogPositive.hi = N3.frac (1052196400587) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G034082P04LogValue.lo = N3.frac (526098200285) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G034082P04LogValue.hi = N3.frac (1052196400587) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (526098200285 : Int) * 549755813888 = (526098200285 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G034082P04LogPositive.lo = q11EdgeS003G034082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1052196400587 : Int) * 1099511627776 = (1052196400587 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G034082P04LogPositive.hi = q11EdgeS003G034082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082P04AtanMagnitude : Rat := ((2018529254374087696579 : Rat) / 615177522025000000000)
def q11EdgeS003G034082P04AtanReduced : Rat := ((615177522025000000000 : Rat) / 2018529254374087696579)
def q11EdgeS003G034082P04AtanRatio : Rat := ((442180833725912303421 : Rat) / 8689294539521350786316)
def q11EdgeS003G034082P04AtanDown : Rat := ((6993993673 : Rat) / 137438953472)
def q11EdgeS003G034082P04AtanUp : Rat := ((55951949385 : Rat) / 1099511627776)
def q11EdgeS003G034082P04AtanIndex : Nat := 1
theorem q11EdgeS003G034082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082P04AtanArgument = q11EdgeS003G034082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082P04AtanArgument = N3.frac (2018529254374087696579) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (2018529254374087696579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2018529254374087696579 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082P04AtanMagnitude = N3.frac (2018529254374087696579) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2018529254374087696579 : Int) * 615177522025000000000 = (2018529254374087696579 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082P04AtanArgument = q11EdgeS003G034082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082P04AtanMagnitude = q11EdgeS003G034082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G034082P04AtanMagnitude = N3.frac (2018529254374087696579) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (1 : Int) * 615177522025000000000 < (2018529254374087696579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1403351732349087696578 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2018529254374087696579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2018529254374087696579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 615177522025000000000 * (2018529254374087696579 : Int) = (615177522025000000000 : Int) * 1 * (2018529254374087696579 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082P04AtanMagnitude) = N3.frac (615177522025000000000) (2018529254374087696579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082P04AtanReduced = N3.frac (615177522025000000000) (2018529254374087696579) := rfl
  have hInt14 : (2018529254374087696579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2018529254374087696579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615177522025000000000 : Int) * 2018529254374087696579 = (615177522025000000000 : Int) * 2018529254374087696579 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082P04AtanMagnitude) = q11EdgeS003G034082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082P04AtanIndex_exact : atIdx q11EdgeS003G034082P04AtanReduced = q11EdgeS003G034082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G034082P04AtanReduced = N3.frac (615177522025000000000) (2018529254374087696579) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2018529254374087696579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2018529254374087696578 rfl
  have hInt12 : (1 : Int) * 2018529254374087696579 ≤ (615177522025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2902890921825912303421 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2018529254374087696579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2018529254374087696578 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (615177522025000000000 : Int) * 8 < (3 : Int) * 2018529254374087696579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134167586922263089736 rfl
  have hBridge25 : q11EdgeS003G034082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G034082P04AtanIndex]
theorem q11EdgeS003G034082P04AtanRatio_exact : (q11EdgeS003G034082P04AtanReduced - (q11EdgeS003G034082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082P04AtanReduced * ((q11EdgeS003G034082P04AtanIndex : Rat) / 4)) = q11EdgeS003G034082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G034082P04AtanReduced = N3.frac (615177522025000000000) (2018529254374087696579) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G034082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G034082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2018529254374087696579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8074117017496350786316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((615177522025000000000 : Int) * 4 - (1 : Int) * 2018529254374087696579) * (8074117017496350786316 : Int) = (442180833725912303421 : Int) * 2018529254374087696579 * 4 := rfl
  have hBridge16 : (q11EdgeS003G034082P04AtanReduced - ((q11EdgeS003G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (442180833725912303421) (8074117017496350786316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2018529254374087696579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2018529254374087696579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615177522025000000000 : Int) * (1 : Int) * (2018529254374087696579 : Int) = (153794380506250000000 : Int) * 2018529254374087696579 * 4 := rfl
  have hBridge22 : (q11EdgeS003G034082P04AtanReduced * ((q11EdgeS003G034082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (153794380506250000000) (2018529254374087696579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2018529254374087696579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2018529254374087696579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2018529254374087696579 + (153794380506250000000 : Int) * 1) * (2018529254374087696579 : Int) = (2172323634880337696579 : Int) * 1 * 2018529254374087696579 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082P04AtanReduced * ((q11EdgeS003G034082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2172323634880337696579) (2018529254374087696579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8074117017496350786316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2018529254374087696579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8689294539521350786316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2172323634880337696579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (442180833725912303421 : Int) * 2018529254374087696579 * (8689294539521350786316 : Int) = (442180833725912303421 : Int) * 8074117017496350786316 * (2172323634880337696579 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P04AtanReduced - ((q11EdgeS003G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P04AtanReduced * ((q11EdgeS003G034082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (442180833725912303421) (8689294539521350786316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082P04AtanRatio = N3.frac (442180833725912303421) (8689294539521350786316) := rfl
  have hInt35 : (8689294539521350786316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8689294539521350786316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (442180833725912303421 : Int) * 8689294539521350786316 = (442180833725912303421 : Int) * 8689294539521350786316 := rfl
  have hBridge38 : ((q11EdgeS003G034082P04AtanReduced - ((q11EdgeS003G034082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P04AtanReduced * ((q11EdgeS003G034082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082P04AtanDown_exact : rdn q11EdgeS003G034082P04AtanRatio = q11EdgeS003G034082P04AtanDown := by
  have hBridge1 : q11EdgeS003G034082P04AtanRatio = N3.frac (442180833725912303421) (8689294539521350786316) := rfl
  have hInt2 : 0 < (8689294539521350786316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55951949384 : Int) * 8689294539521350786316 ≤ (442180833725912303421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3360428981787891592352 rfl
  have hInt4 : (442180833725912303421 : Int) * 1099511627776 < ((55951949384 : Int)+1) * 8689294539521350786316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5328865557733459193963 rfl
  have hBridge5 : (rdn q11EdgeS003G034082P04AtanRatio) = N3.frac (55951949384) 1099511627776 := root129_rdn_cert (55951949384 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55951949384 : Int) * 137438953472 = (6993993673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082P04AtanRatio) = q11EdgeS003G034082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082P04AtanUp_exact : rup q11EdgeS003G034082P04AtanRatio = q11EdgeS003G034082P04AtanUp := by
  have hBridge1 : q11EdgeS003G034082P04AtanRatio = N3.frac (442180833725912303421) (8689294539521350786316) := rfl
  have hInt2 : 0 < (8689294539521350786316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55951949385 : Int)-1) * 8689294539521350786316 < (442180833725912303421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3360428981787891592351 rfl
  have hInt4 : (442180833725912303421 : Int) * 1099511627776 ≤ (55951949385 : Int) * 8689294539521350786316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5328865557733459193964 rfl
  have hBridge5 : (rup q11EdgeS003G034082P04AtanRatio) = N3.frac (55951949385) 1099511627776 := root129_rup_cert (55951949385 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P04AtanUp = N3.frac (55951949385) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55951949385 : Int) * 1099511627776 = (55951949385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082P04AtanRatio) = q11EdgeS003G034082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082P04AtanH0 : Rat := ((8325822987643907212786165204457759837162528822504434309312740945143564975858258673280649827745855402486105138000917 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G034082P04AtanH1 : Rat := ((146820479173909797755869899579662567407429634639457868577018872317421468689980699734633699067 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G034082P04AtanH2 : Rat := ((4662188496817089523129754945516468093807665638328997912998898410814197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G034082P04AtanH3 : Rat := ((35253383437447246781590603342151490382206666655 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G034082P04AtanH4 : Rat := ((207343881718782713124263 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G034082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P04AtanP1 : Rat := ((48915947497964030929 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G034082P04AtanP2 : Rat := ((2392769919623573537626825625058068603041 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G034082P04AtanP3 : Rat := ((117044607763014337378570325181892896525223426092712347455089 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G034082P04AtanP4 : Rat := ((5725347888255402567624609963023072476782015149961289053825475413909133234447681 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G034082P04AtanP5 : Rat := ((280060816709480507368087456882875862739810592797591493934877018148440408892158036822993829716325649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G034082P04AtanP6 : Rat := ((13699440206397876089871226910812455676161199791160167956430940993761564551108405331545605829812030800461147774871997921 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G034082P04AtanH6_exact : hsum (-q11EdgeS003G034082P04AtanDown ^ 2) 6 0 = q11EdgeS003G034082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge8 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (-48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082P04AtanH5_exact : hsum (-q11EdgeS003G034082P04AtanDown ^ 2) 5 1 = q11EdgeS003G034082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge8 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (-48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-48915947497964030929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH6)) = q11EdgeS003G034082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P04AtanDown ^ 2) 5 0 q11EdgeS003G034082P04AtanH6 q11EdgeS003G034082P04AtanH5 q11EdgeS003G034082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_28aecda50364b7de : q11EdgeS003G034082P04AtanH4 = N3.frac (207343881718782713124263) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanH4_exact : hsum (-q11EdgeS003G034082P04AtanDown ^ 2) 4 2 = q11EdgeS003G034082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge8 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (-48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P04AtanH4 = N3.frac (207343881718782713124263) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_28aecda50364b7de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48915947497964030929 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-48915947497964030929 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH5) = N3.frac (-48915947497964030929) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-48915947497964030929 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207343881718782713124263 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH5)) = N3.frac (207343881718782713124263) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207343881718782713124263 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207343881718782713124263 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH5)) = q11EdgeS003G034082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P04AtanDown ^ 2) 4 1 q11EdgeS003G034082P04AtanH5 q11EdgeS003G034082P04AtanH4 q11EdgeS003G034082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a4a65795a9561d1 : q11EdgeS003G034082P04AtanH3 = N3.frac (35253383437447246781590603342151490382206666655) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanH3_exact : hsum (-q11EdgeS003G034082P04AtanDown ^ 2) 3 3 = q11EdgeS003G034082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge8 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (-48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P04AtanH3 = N3.frac (35253383437447246781590603342151490382206666655) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9a4a65795a9561d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P04AtanH4 = N3.frac (207343881718782713124263) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_28aecda50364b7de
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48915947497964030929 : Int) * (207343881718782713124263 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-10142422432180039228853485960502034752330327 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH4) = N3.frac (-10142422432180039228853485960502034752330327) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-10142422432180039228853485960502034752330327 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35253383437447246781590603342151490382206666655 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH4)) = N3.frac (35253383437447246781590603342151490382206666655) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35253383437447246781590603342151490382206666655 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35253383437447246781590603342151490382206666655 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH4)) = q11EdgeS003G034082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P04AtanDown ^ 2) 3 2 q11EdgeS003G034082P04AtanH4 q11EdgeS003G034082P04AtanH3 q11EdgeS003G034082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_da007c03c8969d32 : q11EdgeS003G034082P04AtanH2 = N3.frac (4662188496817089523129754945516468093807665638328997912998898410814197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanH2_exact : hsum (-q11EdgeS003G034082P04AtanDown ^ 2) 2 4 = q11EdgeS003G034082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge8 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (-48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P04AtanH2 = N3.frac (4662188496817089523129754945516468093807665638328997912998898410814197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_da007c03c8969d32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P04AtanH3 = N3.frac (35253383437447246781590603342151490382206666655) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9a4a65795a9561d1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-48915947497964030929 : Int) * (35253383437447246781590603342151490382206666655 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1724452653351764259261083661936584079993926575231253870460412972495 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH3) = N3.frac (-1724452653351764259261083661936584079993926575231253870460412972495) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1724452653351764259261083661936584079993926575231253870460412972495 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4662188496817089523129754945516468093807665638328997912998898410814197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH3)) = N3.frac (4662188496817089523129754945516468093807665638328997912998898410814197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4662188496817089523129754945516468093807665638328997912998898410814197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4662188496817089523129754945516468093807665638328997912998898410814197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH3)) = q11EdgeS003G034082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P04AtanDown ^ 2) 2 3 q11EdgeS003G034082P04AtanH3 q11EdgeS003G034082P04AtanH2 q11EdgeS003G034082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1325fd76a4689369 : q11EdgeS003G034082P04AtanH1 = N3.frac (146820479173909797755869899579662567407429634639457868577018872317421468689980699734633699067) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanH1_exact : hsum (-q11EdgeS003G034082P04AtanDown ^ 2) 1 5 = q11EdgeS003G034082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge8 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (-48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P04AtanH1 = N3.frac (146820479173909797755869899579662567407429634639457868577018872317421468689980699734633699067) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1325fd76a4689369
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P04AtanH2 = N3.frac (4662188496817089523129754945516468093807665638328997912998898410814197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_da007c03c8969d32
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-48915947497964030929 : Int) * (4662188496817089523129754945516468093807665638328997912998898410814197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-228055367735916596633523552389418593473240028301904515777516370347931386685168742980299013 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH2) = N3.frac (-228055367735916596633523552389418593473240028301904515777516370347931386685168742980299013) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-228055367735916596633523552389418593473240028301904515777516370347931386685168742980299013 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146820479173909797755869899579662567407429634639457868577018872317421468689980699734633699067 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH2)) = N3.frac (146820479173909797755869899579662567407429634639457868577018872317421468689980699734633699067) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146820479173909797755869899579662567407429634639457868577018872317421468689980699734633699067 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146820479173909797755869899579662567407429634639457868577018872317421468689980699734633699067 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH2)) = q11EdgeS003G034082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P04AtanDown ^ 2) 1 4 q11EdgeS003G034082P04AtanH2 q11EdgeS003G034082P04AtanH1 q11EdgeS003G034082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4f460883533085af : q11EdgeS003G034082P04AtanH0 = N3.frac (8325822987643907212786165204457759837162528822504434309312740945143564975858258673280649827745855402486105138000917) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanH0_exact : hsum (-q11EdgeS003G034082P04AtanDown ^ 2) 0 6 = q11EdgeS003G034082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge8 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (-48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P04AtanH0 = N3.frac (8325822987643907212786165204457759837162528822504434309312740945143564975858258673280649827745855402486105138000917) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4f460883533085af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P04AtanH1 = N3.frac (146820479173909797755869899579662567407429634639457868577018872317421468689980699734633699067) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1325fd76a4689369
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-48915947497964030929 : Int) * (146820479173909797755869899579662567407429634639457868577018872317421468689980699734633699067 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-7181862850896893082174269846294229890772970230109923136040588408157798692390421479508410363045518863685266443243 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH1) = N3.frac (-7181862850896893082174269846294229890772970230109923136040588408157798692390421479508410363045518863685266443243) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-7181862850896893082174269846294229890772970230109923136040588408157798692390421479508410363045518863685266443243 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8325822987643907212786165204457759837162528822504434309312740945143564975858258673280649827745855402486105138000917 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH1)) = N3.frac (8325822987643907212786165204457759837162528822504434309312740945143564975858258673280649827745855402486105138000917) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8325822987643907212786165204457759837162528822504434309312740945143564975858258673280649827745855402486105138000917 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8325822987643907212786165204457759837162528822504434309312740945143564975858258673280649827745855402486105138000917 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P04AtanDown ^ 2)) * q11EdgeS003G034082P04AtanH1)) = q11EdgeS003G034082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P04AtanDown ^ 2) 0 5 q11EdgeS003G034082P04AtanH1 q11EdgeS003G034082P04AtanH0 q11EdgeS003G034082P04AtanH1_exact hBridge33
theorem q11EdgeS003G034082P04AtanP0_exact : (q11EdgeS003G034082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G034082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ba1a44d2e9122479 : q11EdgeS003G034082P04AtanP1 = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanP1_exact : (q11EdgeS003G034082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G034082P04AtanP1 = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ba1a44d2e9122479
  have hBridge2 : q11EdgeS003G034082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge10 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (48915947497964030929 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P04AtanP0 * (q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48915947497964030929 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (48915947497964030929 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P04AtanP0 * (q11EdgeS003G034082P04AtanDown ^ 2)) = q11EdgeS003G034082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04AtanDown ^ 2) 0 q11EdgeS003G034082P04AtanP0 q11EdgeS003G034082P04AtanP1 q11EdgeS003G034082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_19881c200b537cb2 : q11EdgeS003G034082P04AtanP2 = N3.frac (2392769919623573537626825625058068603041) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanP2_exact : (q11EdgeS003G034082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G034082P04AtanP2 = N3.frac (2392769919623573537626825625058068603041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_19881c200b537cb2
  have hBridge2 : q11EdgeS003G034082P04AtanP1 = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ba1a44d2e9122479
  have hBridge3 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge10 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48915947497964030929 : Int) * (48915947497964030929 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2392769919623573537626825625058068603041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P04AtanP1 * (q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (2392769919623573537626825625058068603041) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2392769919623573537626825625058068603041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2392769919623573537626825625058068603041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P04AtanP1 * (q11EdgeS003G034082P04AtanDown ^ 2)) = q11EdgeS003G034082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04AtanDown ^ 2) 1 q11EdgeS003G034082P04AtanP1 q11EdgeS003G034082P04AtanP2 q11EdgeS003G034082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_92e83d3d7bfb2440 : q11EdgeS003G034082P04AtanP3 = N3.frac (117044607763014337378570325181892896525223426092712347455089) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanP3_exact : (q11EdgeS003G034082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G034082P04AtanP3 = N3.frac (117044607763014337378570325181892896525223426092712347455089) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_92e83d3d7bfb2440
  have hBridge2 : q11EdgeS003G034082P04AtanP2 = N3.frac (2392769919623573537626825625058068603041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_19881c200b537cb2
  have hBridge3 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge10 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2392769919623573537626825625058068603041 : Int) * (48915947497964030929 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (117044607763014337378570325181892896525223426092712347455089 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P04AtanP2 * (q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (117044607763014337378570325181892896525223426092712347455089) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117044607763014337378570325181892896525223426092712347455089 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (117044607763014337378570325181892896525223426092712347455089 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P04AtanP2 * (q11EdgeS003G034082P04AtanDown ^ 2)) = q11EdgeS003G034082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04AtanDown ^ 2) 2 q11EdgeS003G034082P04AtanP2 q11EdgeS003G034082P04AtanP3 q11EdgeS003G034082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_adfbd7a703d6a7d5 : q11EdgeS003G034082P04AtanP4 = N3.frac (5725347888255402567624609963023072476782015149961289053825475413909133234447681) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanP4_exact : (q11EdgeS003G034082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G034082P04AtanP4 = N3.frac (5725347888255402567624609963023072476782015149961289053825475413909133234447681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_adfbd7a703d6a7d5
  have hBridge2 : q11EdgeS003G034082P04AtanP3 = N3.frac (117044607763014337378570325181892896525223426092712347455089) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_92e83d3d7bfb2440
  have hBridge3 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge10 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117044607763014337378570325181892896525223426092712347455089 : Int) * (48915947497964030929 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (5725347888255402567624609963023072476782015149961289053825475413909133234447681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P04AtanP3 * (q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (5725347888255402567624609963023072476782015149961289053825475413909133234447681) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5725347888255402567624609963023072476782015149961289053825475413909133234447681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (5725347888255402567624609963023072476782015149961289053825475413909133234447681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P04AtanP3 * (q11EdgeS003G034082P04AtanDown ^ 2)) = q11EdgeS003G034082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04AtanDown ^ 2) 3 q11EdgeS003G034082P04AtanP3 q11EdgeS003G034082P04AtanP4 q11EdgeS003G034082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5074510454231c1d : q11EdgeS003G034082P04AtanP5 = N3.frac (280060816709480507368087456882875862739810592797591493934877018148440408892158036822993829716325649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanP5_exact : (q11EdgeS003G034082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G034082P04AtanP5 = N3.frac (280060816709480507368087456882875862739810592797591493934877018148440408892158036822993829716325649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5074510454231c1d
  have hBridge2 : q11EdgeS003G034082P04AtanP4 = N3.frac (5725347888255402567624609963023072476782015149961289053825475413909133234447681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_adfbd7a703d6a7d5
  have hBridge3 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge10 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5725347888255402567624609963023072476782015149961289053825475413909133234447681 : Int) * (48915947497964030929 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (280060816709480507368087456882875862739810592797591493934877018148440408892158036822993829716325649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P04AtanP4 * (q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (280060816709480507368087456882875862739810592797591493934877018148440408892158036822993829716325649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280060816709480507368087456882875862739810592797591493934877018148440408892158036822993829716325649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (280060816709480507368087456882875862739810592797591493934877018148440408892158036822993829716325649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P04AtanP4 * (q11EdgeS003G034082P04AtanDown ^ 2)) = q11EdgeS003G034082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04AtanDown ^ 2) 4 q11EdgeS003G034082P04AtanP4 q11EdgeS003G034082P04AtanP5 q11EdgeS003G034082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cb6176098705549d : q11EdgeS003G034082P04AtanP6 = N3.frac (13699440206397876089871226910812455676161199791160167956430940993761564551108405331545605829812030800461147774871997921) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanP6_exact : (q11EdgeS003G034082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G034082P04AtanP6 = N3.frac (13699440206397876089871226910812455676161199791160167956430940993761564551108405331545605829812030800461147774871997921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_cb6176098705549d
  have hBridge2 : q11EdgeS003G034082P04AtanP5 = N3.frac (280060816709480507368087456882875862739810592797591493934877018148440408892158036822993829716325649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5074510454231c1d
  have hBridge3 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6993993673 : Int) * (6993993673 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (48915947497964030929 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P04AtanDown ^ 2) = (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanDown) := pow_two q11EdgeS003G034082P04AtanDown
  have hBridge10 : (q11EdgeS003G034082P04AtanDown ^ 2) = N3.frac (48915947497964030929) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (280060816709480507368087456882875862739810592797591493934877018148440408892158036822993829716325649 : Int) * (48915947497964030929 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (13699440206397876089871226910812455676161199791160167956430940993761564551108405331545605829812030800461147774871997921 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P04AtanP5 * (q11EdgeS003G034082P04AtanDown ^ 2)) = N3.frac (13699440206397876089871226910812455676161199791160167956430940993761564551108405331545605829812030800461147774871997921) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13699440206397876089871226910812455676161199791160167956430940993761564551108405331545605829812030800461147774871997921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (13699440206397876089871226910812455676161199791160167956430940993761564551108405331545605829812030800461147774871997921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P04AtanP5 * (q11EdgeS003G034082P04AtanDown ^ 2)) = q11EdgeS003G034082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P04AtanDown ^ 2) 5 q11EdgeS003G034082P04AtanP5 q11EdgeS003G034082P04AtanP6 q11EdgeS003G034082P04AtanP5_exact hBridge19
def q11EdgeS003G034082P04AtanSeries : QI := ⟨((14299321797654184679111246011064354894362206504216172422942334324088824763438627424274170254546815526282676290766159405365919566504920355132164803727 : Rat) / (45045 * 2 ^ 481)), ((14299321797909970111350051504237277580081612689778659666293908308431636470070933302107938619784174071420081330461931745047428349663236553073665766257 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G034082P04AtanShifted : QI := ⟨((7934256662478859094120549424363276478084821943047018731056205821086768076571660821287524714560986313625887121686817586561245074718016799831468806414276383236944223 : Rat) / (4295825958251953125 * 2 ^ 481)), ((7934256662503252693897893379114182293778652659602291782158019747563073676603905387138647365197459388974806207508517904234459643772407825685083878549047173646651041 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G034082P04AtanPositive : QI := ⟨((34196035356889723905245416466753949188440948823212625613082211536174696958348091616613330439479489176430443086177425752385158943837707703205778767633702538057085279 : Rat) / (4295825958251953125 * 2 ^ 481)), ((34196035356914117505156865306080683432462896955402085576951860701428490909716291540250941499134608818512073190001154531362937420622548177958019646638431768114106017 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G034082P04AtanValue : QI := ⟨((87615513171 : Rat) / 68719476736), ((700924105369 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_18491e2ca0a2679a : q11EdgeS003G034082P04AtanSeries.lo = N3.frac (14299321797654184679111246011064354894362206504216172422942334324088824763438627424274170254546815526282676290766159405365919566504920355132164803727) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e4d336151a4eedc : q11EdgeS003G034082P04AtanSeries.hi = N3.frac (14299321797909970111350051504237277580081612689778659666293908308431636470070933302107938619784174071420081330461931745047428349663236553073665766257) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanSeries_exact : atser q11EdgeS003G034082P04AtanRatio = q11EdgeS003G034082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082P04AtanRatio q11EdgeS003G034082P04AtanDown q11EdgeS003G034082P04AtanUp q11EdgeS003G034082P04AtanH0 q11EdgeS003G034082P04AtanP6 q11EdgeS003G034082P04AtanSeries
    q11EdgeS003G034082P04AtanDown_exact q11EdgeS003G034082P04AtanUp_exact q11EdgeS003G034082P04AtanH0_exact q11EdgeS003G034082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P04AtanDown = N3.frac (6993993673) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G034082P04AtanUp = N3.frac (55951949385) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P04AtanH0 = N3.frac (8325822987643907212786165204457759837162528822504434309312740945143564975858258673280649827745855402486105138000917) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4f460883533085af
  have hBridge7 : q11EdgeS003G034082P04AtanP6 = N3.frac (13699440206397876089871226910812455676161199791160167956430940993761564551108405331545605829812030800461147774871997921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_cb6176098705549d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6993993673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6993993673 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G034082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6993993673 : Int) * (8325822987643907212786165204457759837162528822504434309312740945143564975858258673280649827745855402486105138000917 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (58230753298099444223225504141910323696868236857276153573777435148622133517817058905722239048583052536960687805591205366198141 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanH0) = N3.frac (58230753298099444223225504141910323696868236857276153573777435148622133517817058905722239048583052536960687805591205366198141) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6993993673 : Int) * (13699440206397876089871226910812455676161199791160167956430940993761564551108405331545605829812030800461147774871997921 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (95813798127188559493197340398969650288664368267463136016895340971804714941033272025949434484657258197706393019772781844343153833 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanP6) = N3.frac (95813798127188559493197340398969650288664368267463136016895340971804714941033272025949434484657258197706393019772781844343153833) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (95813798127188559493197340398969650288664368267463136016895340971804714941033272025949434484657258197706393019772781844343153833 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (95813798127188559493197340398969650288664368267463136016895340971804714941033272025949434484657258197706393019772781844343153833 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanP6) / (13 : Rat)) = N3.frac (95813798127188559493197340398969650288664368267463136016895340971804714941033272025949434484657258197706393019772781844343153833) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((58230753298099444223225504141910323696868236857276153573777435148622133517817058905722239048583052536960687805591205366198141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (95813798127188559493197340398969650288664368267463136016895340971804714941033272025949434484657258197706393019772781844343153833 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (14299321797654184679111246011064354894362206504216172422942334324088824763438627424274170254546815526282676290766159405365919566504920355132164803727 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanH0) - ((q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanP6) / (13 : Rat))) = N3.frac (14299321797654184679111246011064354894362206504216172422942334324088824763438627424274170254546815526282676290766159405365919566504920355132164803727) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((58230753298099444223225504141910323696868236857276153573777435148622133517817058905722239048583052536960687805591205366198141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (95813798127188559493197340398969650288664368267463136016895340971804714941033272025949434484657258197706393019772781844343153833 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (14299321797654185343100867032481072182219775469075848923386406417608357360523340358880844795907390666112257269440958715471223193530298536430220866417 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanH0) + ((q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanP6) / (13 : Rat))) = N3.frac (14299321797654185343100867032481072182219775469075848923386406417608357360523340358880844795907390666112257269440958715471223193530298536430220866417) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55951949385 : Int) * 137438953472 - (6993993673 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G034082P04AtanUp - q11EdgeS003G034082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14299321797654185343100867032481072182219775469075848923386406417608357360523340358880844795907390666112257269440958715471223193530298536430220866417 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (14299321797909970111350051504237277580081612689778659666293908308431636470070933302107938619784174071420081330461931745047428349663236553073665766257 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanH0) + ((q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P04AtanUp - q11EdgeS003G034082P04AtanDown)) = N3.frac (14299321797909970111350051504237277580081612689778659666293908308431636470070933302107938619784174071420081330461931745047428349663236553073665766257) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G034082P04AtanSeries.lo = N3.frac (14299321797654184679111246011064354894362206504216172422942334324088824763438627424274170254546815526282676290766159405365919566504920355132164803727) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18491e2ca0a2679a
  have hBridge52 : q11EdgeS003G034082P04AtanSeries.hi = N3.frac (14299321797909970111350051504237277580081612689778659666293908308431636470070933302107938619784174071420081330461931745047428349663236553073665766257) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9e4d336151a4eedc
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14299321797654184679111246011064354894362206504216172422942334324088824763438627424274170254546815526282676290766159405365919566504920355132164803727 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (14299321797654184679111246011064354894362206504216172422942334324088824763438627424274170254546815526282676290766159405365919566504920355132164803727 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanH0) - ((q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanP6) / (13 : Rat))) = q11EdgeS003G034082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14299321797909970111350051504237277580081612689778659666293908308431636470070933302107938619784174071420081330461931745047428349663236553073665766257 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (14299321797909970111350051504237277580081612689778659666293908308431636470070933302107938619784174071420081330461931745047428349663236553073665766257 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanH0) + ((q11EdgeS003G034082P04AtanDown * q11EdgeS003G034082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P04AtanUp - q11EdgeS003G034082P04AtanDown)) = q11EdgeS003G034082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_06b5eceb95f0ba4f : q11EdgeS003G034082P04AtanShifted.lo = N3.frac (7934256662478859094120549424363276478084821943047018731056205821086768076571660821287524714560986313625887121686817586561245074718016799831468806414276383236944223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18be0a5c60992839 : q11EdgeS003G034082P04AtanShifted.hi = N3.frac (7934256662503252693897893379114182293778652659602291782158019747563073676603905387138647365197459388974806207508517904234459643772407825685083878549047173646651041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanShifted_exact : atanS q11EdgeS003G034082P04AtanReduced = q11EdgeS003G034082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082P04AtanReduced q11EdgeS003G034082P04AtanRatio q11EdgeS003G034082P04AtanIndex q11EdgeS003G034082P04AtanSeries q11EdgeS003G034082P04AtanShifted
    q11EdgeS003G034082P04AtanIndex_exact q11EdgeS003G034082P04AtanRatio_exact q11EdgeS003G034082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082P04AtanSeries.lo = N3.frac (14299321797654184679111246011064354894362206504216172422942334324088824763438627424274170254546815526282676290766159405365919566504920355132164803727) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18491e2ca0a2679a
  have hBridge9 : q11EdgeS003G034082P04AtanSeries.hi = N3.frac (14299321797909970111350051504237277580081612689778659666293908308431636470070933302107938619784174071420081330461931745047428349663236553073665766257) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9e4d336151a4eedc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (14299321797654184679111246011064354894362206504216172422942334324088824763438627424274170254546815526282676290766159405365919566504920355132164803727 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (7934256662478859094120549424363276478084821943047018731056205821086768076571660821287524714560986313625887121686817586561245074718016799831468806414276383236944223 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G034082P04AtanSeries.lo) = N3.frac (7934256662478859094120549424363276478084821943047018731056205821086768076571660821287524714560986313625887121686817586561245074718016799831468806414276383236944223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (14299321797909970111350051504237277580081612689778659666293908308431636470070933302107938619784174071420081330461931745047428349663236553073665766257 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (7934256662503252693897893379114182293778652659602291782158019747563073676603905387138647365197459388974806207508517904234459643772407825685083878549047173646651041 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G034082P04AtanSeries.hi) = N3.frac (7934256662503252693897893379114182293778652659602291782158019747563073676603905387138647365197459388974806207508517904234459643772407825685083878549047173646651041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082P04AtanShifted.lo = N3.frac (7934256662478859094120549424363276478084821943047018731056205821086768076571660821287524714560986313625887121686817586561245074718016799831468806414276383236944223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_06b5eceb95f0ba4f
  have hBridge21 : q11EdgeS003G034082P04AtanShifted.hi = N3.frac (7934256662503252693897893379114182293778652659602291782158019747563073676603905387138647365197459388974806207508517904234459643772407825685083878549047173646651041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18be0a5c60992839
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7934256662478859094120549424363276478084821943047018731056205821086768076571660821287524714560986313625887121686817586561245074718016799831468806414276383236944223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (7934256662478859094120549424363276478084821943047018731056205821086768076571660821287524714560986313625887121686817586561245074718016799831468806414276383236944223 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G034082P04AtanSeries.lo) = q11EdgeS003G034082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (7934256662503252693897893379114182293778652659602291782158019747563073676603905387138647365197459388974806207508517904234459643772407825685083878549047173646651041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (7934256662503252693897893379114182293778652659602291782158019747563073676603905387138647365197459388974806207508517904234459643772407825685083878549047173646651041 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G034082P04AtanSeries.hi) = q11EdgeS003G034082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ba5b6d28a1bed63e : q11EdgeS003G034082P04AtanPositive.lo = N3.frac (34196035356889723905245416466753949188440948823212625613082211536174696958348091616613330439479489176430443086177425752385158943837707703205778767633702538057085279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5c8fefa8f7410f2 : q11EdgeS003G034082P04AtanPositive.hi = N3.frac (34196035356914117505156865306080683432462896955402085576951860701428490909716291540250941499134608818512073190001154531362937420622548177958019646638431768114106017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G034082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P04AtanPositive_exact : atanP q11EdgeS003G034082P04AtanMagnitude = q11EdgeS003G034082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082P04AtanMagnitude q11EdgeS003G034082P04AtanReduced q11EdgeS003G034082P04AtanShifted q11EdgeS003G034082P04AtanPositive
    q11EdgeS003G034082P04AtanReduced_exact q11EdgeS003G034082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P04AtanMagnitude = N3.frac (2018529254374087696579) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (1 : Int) * 615177522025000000000 < (2018529254374087696579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1403351732349087696578 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082P04AtanShifted.lo = N3.frac (7934256662478859094120549424363276478084821943047018731056205821086768076571660821287524714560986313625887121686817586561245074718016799831468806414276383236944223) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_06b5eceb95f0ba4f
  have hBridge24 : q11EdgeS003G034082P04AtanShifted.hi = N3.frac (7934256662503252693897893379114182293778652659602291782158019747563073676603905387138647365197459388974806207508517904234459643772407825685083878549047173646651041) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18be0a5c60992839
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (7934256662503252693897893379114182293778652659602291782158019747563073676603905387138647365197459388974806207508517904234459643772407825685083878549047173646651041 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (34196035356889723905245416466753949188440948823212625613082211536174696958348091616613330439479489176430443086177425752385158943837707703205778767633702538057085279 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P04AtanShifted.hi) = N3.frac (34196035356889723905245416466753949188440948823212625613082211536174696958348091616613330439479489176430443086177425752385158943837707703205778767633702538057085279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (7934256662478859094120549424363276478084821943047018731056205821086768076571660821287524714560986313625887121686817586561245074718016799831468806414276383236944223 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (34196035356914117505156865306080683432462896955402085576951860701428490909716291540250941499134608818512073190001154531362937420622548177958019646638431768114106017 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P04AtanShifted.lo) = N3.frac (34196035356914117505156865306080683432462896955402085576951860701428490909716291540250941499134608818512073190001154531362937420622548177958019646638431768114106017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082P04AtanPositive.lo = N3.frac (34196035356889723905245416466753949188440948823212625613082211536174696958348091616613330439479489176430443086177425752385158943837707703205778767633702538057085279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ba5b6d28a1bed63e
  have hBridge46 : q11EdgeS003G034082P04AtanPositive.hi = N3.frac (34196035356914117505156865306080683432462896955402085576951860701428490909716291540250941499134608818512073190001154531362937420622548177958019646638431768114106017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a5c8fefa8f7410f2
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (34196035356889723905245416466753949188440948823212625613082211536174696958348091616613330439479489176430443086177425752385158943837707703205778767633702538057085279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (34196035356889723905245416466753949188440948823212625613082211536174696958348091616613330439479489176430443086177425752385158943837707703205778767633702538057085279 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P04AtanShifted.hi) = q11EdgeS003G034082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (34196035356914117505156865306080683432462896955402085576951860701428490909716291540250941499134608818512073190001154531362937420622548177958019646638431768114106017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (34196035356914117505156865306080683432462896955402085576951860701428490909716291540250941499134608818512073190001154531362937420622548177958019646638431768114106017 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P04AtanShifted.lo) = q11EdgeS003G034082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082P04AtanValue_exact : atanI q11EdgeS003G034082P04AtanArgument = q11EdgeS003G034082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082P04AtanArgument q11EdgeS003G034082P04AtanMagnitude q11EdgeS003G034082P04AtanPositive q11EdgeS003G034082P04AtanValue
    q11EdgeS003G034082P04AtanMagnitude_exact q11EdgeS003G034082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P04AtanArgument = N3.frac (2018529254374087696579) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (2018529254374087696579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2018529254374087696579 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P04AtanPositive.lo = N3.frac (34196035356889723905245416466753949188440948823212625613082211536174696958348091616613330439479489176430443086177425752385158943837707703205778767633702538057085279) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ba5b6d28a1bed63e
  have hBridge10 : q11EdgeS003G034082P04AtanPositive.hi = N3.frac (34196035356914117505156865306080683432462896955402085576951860701428490909716291540250941499134608818512073190001154531362937420622548177958019646638431768114106017) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a5c8fefa8f7410f2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1401848210736 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (34196035356889723905245416466753949188440948823212625613082211536174696958348091616613330439479489176430443086177425752385158943837707703205778767633702538057085279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22892114244724438902597983903593233810151770316581659417110221098223238481629846153325778871984850384914729823216982874375911066387778189422517336928423523337109504 rfl
  have hInt13 : (34196035356889723905245416466753949188440948823212625613082211536174696958348091616613330439479489176430443086177425752385158943837707703205778767633702538057085279 : Int) * 1099511627776 < ((1401848210736 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3928862670441246763025499223244148743415277438916010850080850459074443322099467193216424728420841875998051722872906905349250307603909740040266663071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS003G034082P04AtanPositive.lo) = N3.frac (1401848210736) 1099511627776 := root129_rdn_cert (1401848210736 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1401848210738 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (34196035356914117505156865306080683432462896955402085576951860701428490909716291540250941499134608818512073190001154531362937420622548177958019646638431768114106017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22892184075512356023657953335488839150860670265784090720157757169478037039689168144164414108782782646753859824921235436688527007721089438098631879050480458705928191 rfl
  have hInt17 : (34196035356914117505156865306080683432462896955402085576951860701428490909716291540250941499134608818512073190001154531362937420622548177958019646638431768114106017 : Int) * 1099511627776 ≤ (1401848210738 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3928792839653329641965529791348543402706377489713579547033314387819644764040145202377789491622909614158921721168654343036634366270598491364152120949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS003G034082P04AtanPositive.hi) = N3.frac (1401848210738) 1099511627776 := root129_rup_cert (1401848210738 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082P04AtanValue.lo = N3.frac (87615513171) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G034082P04AtanValue.hi = N3.frac (700924105369) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1401848210736 : Int) * 68719476736 = (87615513171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082P04AtanPositive.lo) = q11EdgeS003G034082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1401848210738 : Int) * 549755813888 = (700924105369 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082P04AtanPositive.hi) = q11EdgeS003G034082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082P04 : EV := ⟨⟨((-112815993507 : Rat) / 549755813888), ((-225631986999 : Rat) / 1099511627776)⟩, ⟨((526098200285 : Rat) / 1099511627776), ((1052196400587 : Rat) / 2199023255552)⟩, ⟨((87615513171 : Rat) / 68719476736), ((700924105369 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G034082P04AtU_exact : edge q11EdgeS003G034082P04U q11EdgeS003G034082Y = q11EdgeS003G034082P04 := by
  refine q11Edge082_exact q11EdgeS003G034082P04U q11EdgeS003G034082Y q11EdgeS003G034082P04LogArgument q11EdgeS003G034082P04AtanArgument q11EdgeS003G034082P04LogValue q11EdgeS003G034082P04AtanValue q11EdgeS003G034082P04
    q11EdgeS003G034082P04LogArgument_exact q11EdgeS003G034082P04AtanArgument_exact q11EdgeS003G034082P04LogValue_exact q11EdgeS003G034082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P04U = N3.frac (2018529254374087696579) (1307732443485794605000) := rfl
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
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (2018529254374087696579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2018529254374087696579 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082P04LogValue.lo = N3.frac (526098200285) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G034082P04LogValue.hi = N3.frac (1052196400587) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (526098200285 : Int) * (1099511627776 : Int) = (526098200285 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.lo) = N3.frac (526098200285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1052196400587 : Int) * (2199023255552 : Int) = (1052196400587 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.hi) = N3.frac (1052196400587) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082P04AtanValue.lo = N3.frac (87615513171) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G034082P04AtanValue.hi = N3.frac (700924105369) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((526098200285 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-573413427491 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.lo) - (1 : Rat)) = N3.frac (-573413427491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2018529254374087696579 : Int) * (-573413427491 : Int) * (1437867027632551953676348948480000 : Int) = (-1157451778241498229991577625253289 : Int) * 1307732443485794605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1157451778241498229991577625253289) (1437867027632551953676348948480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (280833403834482803452411904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (87615513171 : Int) * (280833403834482803452411904 : Int) = (168434669635889156535234375 : Int) * 261546488697158921 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082P04AtanValue.lo) = N3.frac (168434669635889156535234375) (280833403834482803452411904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1437867027632551953676348948480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (280833403834482803452411904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (84580413390150114922138173440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1157451778241498229991577625253289 : Int) * 280833403834482803452411904 + (168434669635889156535234375 : Int) * 1437867027632551953676348948480000) * (84580413390150114922138173440000 : Int) = (-17356839394455632266539860309017 : Int) * 1437867027632551953676348948480000 * 280833403834482803452411904 := rfl
  have hBridge57 : ((q11EdgeS003G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P04AtanValue.lo)) = N3.frac (-17356839394455632266539860309017) (84580413390150114922138173440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1052196400587 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1146826854965 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1146826854965) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (575146811053020781470539579392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2018529254374087696579 : Int) * (-1146826854965 : Int) * (575146811053020781470539579392000 : Int) = (-462980711289736292531759151932947 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.hi) - (1 : Rat))) = N3.frac (-462980711289736292531759151932947) (575146811053020781470539579392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (700924105369 : Int) * (2246667230675862427619295232 : Int) = (1347477357089035682038203125 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082P04AtanValue.hi) = N3.frac (1347477357089035682038203125) (2246667230675862427619295232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (575146811053020781470539579392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (575146811053020781470539579392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-462980711289736292531759151932947 : Int) * 2246667230675862427619295232 + (1347477357089035682038203125 : Int) * 575146811053020781470539579392000) * (575146811053020781470539579392000 : Int) = (-118026507874943157929979151932947 : Int) * 575146811053020781470539579392000 * 2246667230675862427619295232 := rfl
  have hBridge77 : ((q11EdgeS003G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P04AtanValue.hi)) = N3.frac (-118026507874943157929979151932947) (575146811053020781470539579392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (84580413390150114922138173440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-225631987014 : Int) * 84580413390150114922138173440000 ≤ (-17356839394455632266539860309017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40588062827977863172823667703808 rfl
  have hInt80 : (-17356839394455632266539860309017 : Int) * 1099511627776 < ((-225631987014 : Int)+1) * 84580413390150114922138173440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43992350562172251749314505736191 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P04AtanValue.lo))) = N3.frac (-225631987014) 1099511627776 := root129_rdn_cert (-225631987014 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (575146811053020781470539579392000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-225631986999 : Int)-1) * 575146811053020781470539579392000 < (-118026507874943157929979151932947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311007056425407288822639129264127 rfl
  have hInt84 : (-118026507874943157929979151932947 : Int) * 1099511627776 ≤ (-225631986999 : Int) * 575146811053020781470539579392000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264139754627613492647900450127872 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P04AtanValue.hi))) = N3.frac (-225631986999) 1099511627776 := root129_rup_cert (-225631986999 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082P04.g.lo = N3.frac (-112815993507) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-225631987014 : Int) * 549755813888 = (-112815993507 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P04AtanValue.lo))) = q11EdgeS003G034082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082P04.g.hi = N3.frac (-225631986999) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-225631986999 : Int) * 1099511627776 = (-225631986999 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P04AtanValue.hi))) = q11EdgeS003G034082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082P04.l.lo = N3.frac (526098200285) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (526098200285 : Int) * 1099511627776 = (526098200285 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.lo) = q11EdgeS003G034082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082P04.l.hi = N3.frac (1052196400587) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1052196400587 : Int) * 2199023255552 = (1052196400587 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P04LogValue.hi) = q11EdgeS003G034082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082P04.a.lo = N3.frac (87615513171) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (87615513171 : Int) * 68719476736 = (87615513171 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G034082P04AtanValue.lo = q11EdgeS003G034082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082P04.a.hi = N3.frac (700924105369) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (700924105369 : Int) * 549755813888 = (700924105369 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G034082P04AtanValue.hi = q11EdgeS003G034082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082P04_exact : edge (q11EdgeS003G034082X - pinnedEdge 4) q11EdgeS003G034082Y = q11EdgeS003G034082P04 := by
  rw [q11EdgeS003G034082P04U_exact]
  exact q11EdgeS003G034082P04AtU_exact

end Li2Lean.P0.Q11Data
end
