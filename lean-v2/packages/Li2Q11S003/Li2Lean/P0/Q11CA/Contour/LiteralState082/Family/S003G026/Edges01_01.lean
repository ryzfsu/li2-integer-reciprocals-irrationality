/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G026.Coordinates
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
def q11EdgeS003G026082P01U : Rat := ((315197742461628380567 : Rat) / 160455079090578102500)
def q11EdgeS003G026082P01LogArgument : Rat := ((102795219237110233627559983672910983241489 : Rat) / 25745832405963674192819587652500506250000)
def q11EdgeS003G026082P01AtanArgument : Rat := ((315197742461628380567 : Rat) / 58699253693750000000)
theorem q11EdgeS003G026082P01U_exact : q11EdgeS003G026082X - pinnedEdge 1 = q11EdgeS003G026082P01U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 32 - (12 : Int) * 320910158181156205000) * (160455079090578102500 : Int) = (315197742461628380567 : Int) * 320910158181156205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G026082X - pinnedEdge 1) = N3.frac (315197742461628380567) (160455079090578102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082P01U = N3.frac (315197742461628380567) (160455079090578102500) := rfl
  have hInt9 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (315197742461628380567 : Int) * 160455079090578102500 = (315197742461628380567 : Int) * 160455079090578102500 := rfl
  have hBridge12 : (q11EdgeS003G026082X - pinnedEdge 1) = q11EdgeS003G026082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082P01LogArgument_exact : q11EdgeS003G026082P01U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082P01LogArgument := by
  have hBridge1 : q11EdgeS003G026082P01U = N3.frac (315197742461628380567) (160455079090578102500) := rfl
  have hInt2 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315197742461628380567 : Int) * (315197742461628380567 : Int) * (25745832405963674192819587652500506250000 : Int) = (99349616852907010608770921172910983241489 : Int) * 160455079090578102500 * 160455079090578102500 := rfl
  have hBridge6 : (q11EdgeS003G026082P01U * q11EdgeS003G026082P01U) = N3.frac (99349616852907010608770921172910983241489) (25745832405963674192819587652500506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01U ^ 2) = (q11EdgeS003G026082P01U * q11EdgeS003G026082P01U) := pow_two q11EdgeS003G026082P01U
  have hBridge8 : (q11EdgeS003G026082P01U ^ 2) = N3.frac (99349616852907010608770921172910983241489) (25745832405963674192819587652500506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt10 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23479701477500000 : Int) * (23479701477500000 : Int) * (4119333184954187870851134024400081 : Int) = (551296381472515683006250000000000 : Int) * 64182031636231241 * 64182031636231241 := rfl
  have hBridge14 : (q11EdgeS003G026082Y * q11EdgeS003G026082Y) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G026082Y ^ 2) = (q11EdgeS003G026082Y * q11EdgeS003G026082Y) := pow_two q11EdgeS003G026082Y
  have hBridge16 : (q11EdgeS003G026082Y ^ 2) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := hBridge15.trans hBridge14
  have hInt17 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((99349616852907010608770921172910983241489 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 25745832405963674192819587652500506250000) * (25745832405963674192819587652500506250000 : Int) = (102795219237110233627559983672910983241489 : Int) * 25745832405963674192819587652500506250000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082P01U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (102795219237110233627559983672910983241489) (25745832405963674192819587652500506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082P01LogArgument = N3.frac (102795219237110233627559983672910983241489) (25745832405963674192819587652500506250000) := rfl
  have hInt23 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102795219237110233627559983672910983241489 : Int) * 25745832405963674192819587652500506250000 = (102795219237110233627559983672910983241489 : Int) * 25745832405963674192819587652500506250000 := rfl
  have hBridge26 : ((q11EdgeS003G026082P01U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082P01AtanArgument_exact : q11EdgeS003G026082P01U / q11EdgeS003G026082Y = q11EdgeS003G026082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G026082P01U = N3.frac (315197742461628380567) (160455079090578102500) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (315197742461628380567 : Int) * 64182031636231241 * (58699253693750000000 : Int) = (315197742461628380567 : Int) * 160455079090578102500 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082P01U / q11EdgeS003G026082Y) = N3.frac (315197742461628380567) (58699253693750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082P01AtanArgument = N3.frac (315197742461628380567) (58699253693750000000) := rfl
  have hInt10 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (315197742461628380567 : Int) * 58699253693750000000 = (315197742461628380567 : Int) * 58699253693750000000 := rfl
  have hBridge13 : (q11EdgeS003G026082P01U / q11EdgeS003G026082Y) = q11EdgeS003G026082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082P01LogK : Int := 2
def q11EdgeS003G026082P01LogDown : Rat := ((548751624383 : Rat) / 549755813888)
def q11EdgeS003G026082P01LogUp : Rat := ((1097503248767 : Rat) / 1099511627776)
def q11EdgeS003G026082P01LogY : Rat := ((-1004189505 : Rat) / 1098507438271)
theorem q11EdgeS003G026082P01LogK_exact : logRed q11EdgeS003G026082P01LogArgument = q11EdgeS003G026082P01LogK := by
  have hBridge1 : q11EdgeS003G026082P01LogArgument = N3.frac (102795219237110233627559983672910983241489) (25745832405963674192819587652500506250000) := rfl
  have hInt2 : (25745832405963674192819587652500506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5460631147045489288849465331080535729409 : Int) * 102795219237110233627559983672910983241489 + (-21802626812854962831958089950710956577169 : Int) * 25745832405963674192819587652500506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082P01LogArgument.num = (102795219237110233627559983672910983241489 : Int) ∧ q11EdgeS003G026082P01LogArgument.den = (25745832405963674192819587652500506250000 : Nat) := N3.canonical hInt2 (5460631147045489288849465331080535729409) (-21802626812854962831958089950710956577169) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 102795219237110233627559983672910983241489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (102795219237110233627559983672910983241489 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 102795219237110233627559983672910983241489 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 25745832405963674192819587652500506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25745832405963674192819587652500506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25745832405963674192819587652500506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102795219237110233627559983672910983241489 : Int) * 1 * (102983329623854696771278350610002025000000 : Int) = (102795219237110233627559983672910983241489 : Int) * 25745832405963674192819587652500506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082P01LogArgument / pow2z (2 : Int)) = N3.frac (102795219237110233627559983672910983241489) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (102795219237110233627559983672910983241489 : Int) * 3 ≤ (4 : Int) * 102983329623854696771278350610002025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103547660784088086202433451421275150275533 rfl
  have hBridge42 : (q11EdgeS003G026082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt45 : (2 : Int) * 102983329623854696771278350610002025000000 ≤ (102795219237110233627559983672910983241489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102418998463621307340123249798728899724467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G026082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G026082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 102795219237110233627559983672910983241489 : Int) - (Nat.log2 25745832405963674192819587652500506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G026082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G026082P01LogDown_exact : rdn (q11EdgeS003G026082P01LogArgument / pow2z q11EdgeS003G026082P01LogK) = q11EdgeS003G026082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G026082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P01LogArgument = N3.frac (102795219237110233627559983672910983241489) (25745832405963674192819587652500506250000) := rfl
  have hInt10 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102795219237110233627559983672910983241489 : Int) * 1 * (102983329623854696771278350610002025000000 : Int) = (102795219237110233627559983672910983241489 : Int) * 25745832405963674192819587652500506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P01LogArgument / pow2z q11EdgeS003G026082P01LogK) = N3.frac (102795219237110233627559983672910983241489) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102983329623854696771278350610002025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1097503248766 : Int) * 102983329623854696771278350610002025000000 ≤ (102795219237110233627559983672910983241489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65483403780330349923118048859476137998464 rfl
  have hInt18 : (102795219237110233627559983672910983241489 : Int) * 1099511627776 < ((1097503248766 : Int)+1) * 102983329623854696771278350610002025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37499925843524346848160301750525887001535 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082P01LogArgument / pow2z q11EdgeS003G026082P01LogK)) = N3.frac (1097503248766) 1099511627776 := root129_rdn_cert (1097503248766 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P01LogDown = N3.frac (548751624383) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1097503248766 : Int) * 549755813888 = (548751624383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082P01LogArgument / pow2z q11EdgeS003G026082P01LogK)) = q11EdgeS003G026082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P01LogUp_exact : rup (q11EdgeS003G026082P01LogArgument / pow2z q11EdgeS003G026082P01LogK) = q11EdgeS003G026082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G026082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P01LogArgument = N3.frac (102795219237110233627559983672910983241489) (25745832405963674192819587652500506250000) := rfl
  have hInt10 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102795219237110233627559983672910983241489 : Int) * 1 * (102983329623854696771278350610002025000000 : Int) = (102795219237110233627559983672910983241489 : Int) * 25745832405963674192819587652500506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P01LogArgument / pow2z q11EdgeS003G026082P01LogK) = N3.frac (102795219237110233627559983672910983241489) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102983329623854696771278350610002025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1097503248767 : Int)-1) * 102983329623854696771278350610002025000000 < (102795219237110233627559983672910983241489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65483403780330349923118048859476137998463 rfl
  have hInt18 : (102795219237110233627559983672910983241489 : Int) * 1099511627776 ≤ (1097503248767 : Int) * 102983329623854696771278350610002025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37499925843524346848160301750525887001536 rfl
  have hBridge19 : (rup (q11EdgeS003G026082P01LogArgument / pow2z q11EdgeS003G026082P01LogK)) = N3.frac (1097503248767) 1099511627776 := root129_rup_cert (1097503248767 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P01LogUp = N3.frac (1097503248767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1097503248767 : Int) * 1099511627776 = (1097503248767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082P01LogArgument / pow2z q11EdgeS003G026082P01LogK)) = q11EdgeS003G026082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P01LogY_exact : logCoordinate q11EdgeS003G026082P01LogDown = q11EdgeS003G026082P01LogY := by
  have hBridge1 : q11EdgeS003G026082P01LogDown = N3.frac (548751624383) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((548751624383 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1004189505 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082P01LogDown - (1 : Rat)) = N3.frac (-1004189505) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((548751624383 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1098507438271 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082P01LogDown + (1 : Rat)) = N3.frac (1098507438271) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1004189505 : Int) * 549755813888 * (1098507438271 : Int) = (-1004189505 : Int) * 549755813888 * (1098507438271 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082P01LogDown - (1 : Rat)) / (q11EdgeS003G026082P01LogDown + (1 : Rat))) = N3.frac (-1004189505) (1098507438271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082P01LogDown = ((q11EdgeS003G026082P01LogDown - (1 : Rat)) / (q11EdgeS003G026082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082P01LogDown = N3.frac (-1004189505) (1098507438271) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt23 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1004189505 : Int) * 1098507438271 = (-1004189505 : Int) * 1098507438271 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082P01LogDown = q11EdgeS003G026082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082P01LogH0 : Rat := ((17911344244493652974397966285930749132600178945559706186990788912444932146036379717759337684498052799331397478082534114132 : Rat) / 17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407)
def q11EdgeS003G026082P01LogH1 : Rat := ((14843020034290882490558961702325668935751757497511339528728093261544721875367251582230976981893607 : Rat) / 44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581)
def q11EdgeS003G026082P01LogH2 : Rat := ((12300317199905865273165467062778609522276565995451620059430693564555229472 : Rat) / 61501549289590973452640072243411247925524672640692169211429231951198659235)
def q11EdgeS003G026082P01LogH3 : Rat := ((1456170706565947716193488009727249338005735794181 : Rat) / 10193188320880094538875183604566946523430873967367)
def q11EdgeS003G026082P01LogH4 : Rat := ((1206719416988447381769916 : Rat) / 10860467327430433879224969)
def q11EdgeS003G026082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P01LogP1 : Rat := ((1008396561952145025 : Rat) / 1206718591936714875469441)
def q11EdgeS003G026082P01LogP2 : Rat := ((1016863626156906259473098198632250625 : Rat) / 1456169760125727791267883372080992360490124852481)
def q11EdgeS003G026082P01LogP3 : Rat := ((1025401784590815561200804059864726005104259862146890625 : Rat) / 1757187122559742098646859206954607083586419218305490548897978055748533121)
def q11EdgeS003G026082P01LogP4 : Rat := ((1034011634200972411924442541692356440354405130187404217143488352812890625 : Rat) / 2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361)
def q11EdgeS003G026082P01LogP5 : Rat := ((1042693776946779596337058983060779996410316019691891779626805141537265728995379189462890625 : Rat) / 2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201)
def q11EdgeS003G026082P01LogP6 : Rat := ((1051448819842029317289594357796486736210635965382112206987276958953355886621226775511294886604764355712890625 : Rat) / 3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641)
theorem q11EdgeS003G026082P01LogH6_exact : hsum (q11EdgeS003G026082P01LogY ^ 2) 6 0 = q11EdgeS003G026082P01LogH6 := by
  have hBridge1 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt2 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge6 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge8 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082P01LogH5_exact : hsum (q11EdgeS003G026082P01LogY ^ 2) 5 1 = q11EdgeS003G026082P01LogH5 := by
  have hBridge1 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt2 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge6 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge8 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008396561952145025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1206718591936714875469441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH6)) = q11EdgeS003G026082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 5 0 q11EdgeS003G026082P01LogH6 q11EdgeS003G026082P01LogH5 q11EdgeS003G026082P01LogH6_exact hBridge32
theorem q11EdgeS003G026082P01LogH4_exact : hsum (q11EdgeS003G026082P01LogY ^ 2) 4 2 = q11EdgeS003G026082P01LogH4 := by
  have hBridge1 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt2 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge6 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge8 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P01LogH4 = N3.frac (1206719416988447381769916) (10860467327430433879224969) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008396561952145025 : Int) * (1 : Int) * (1206718591936714875469441 : Int) = (91672414722922275 : Int) * 1206718591936714875469441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH5) = N3.frac (91672414722922275) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10860467327430433879224969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1206718591936714875469441 + (91672414722922275 : Int) * 9) * (10860467327430433879224969 : Int) = (1206719416988447381769916 : Int) * 9 * 1206718591936714875469441 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH5)) = N3.frac (1206719416988447381769916) (10860467327430433879224969) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10860467327430433879224969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10860467327430433879224969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1206719416988447381769916 : Int) * 10860467327430433879224969 = (1206719416988447381769916 : Int) * 10860467327430433879224969 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH5)) = q11EdgeS003G026082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 4 1 q11EdgeS003G026082P01LogH5 q11EdgeS003G026082P01LogH4 q11EdgeS003G026082P01LogH5_exact hBridge32
theorem q11EdgeS003G026082P01LogH3_exact : hsum (q11EdgeS003G026082P01LogY ^ 2) 3 3 = q11EdgeS003G026082P01LogH3 := by
  have hBridge1 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt2 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge6 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge8 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P01LogH3 = N3.frac (1456170706565947716193488009727249338005735794181) (10193188320880094538875183604566946523430873967367) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P01LogH4 = N3.frac (1206719416988447381769916) (10860467327430433879224969) := rfl
  have hInt19 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10860467327430433879224969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1456169760125727791267883372080992360490124852481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008396561952145025 : Int) * (1206719416988447381769916 : Int) * (1456169760125727791267883372080992360490124852481 : Int) = (135205745703560800662520893853930801563100 : Int) * 1206718591936714875469441 * 10860467327430433879224969 := rfl
  have hBridge23 : ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH4) = N3.frac (135205745703560800662520893853930801563100) (1456169760125727791267883372080992360490124852481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1456169760125727791267883372080992360490124852481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10193188320880094538875183604566946523430873967367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1456169760125727791267883372080992360490124852481 + (135205745703560800662520893853930801563100 : Int) * 7) * (10193188320880094538875183604566946523430873967367 : Int) = (1456170706565947716193488009727249338005735794181 : Int) * 7 * 1456169760125727791267883372080992360490124852481 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH4)) = N3.frac (1456170706565947716193488009727249338005735794181) (10193188320880094538875183604566946523430873967367) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10193188320880094538875183604566946523430873967367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10193188320880094538875183604566946523430873967367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1456170706565947716193488009727249338005735794181 : Int) * 10193188320880094538875183604566946523430873967367 = (1456170706565947716193488009727249338005735794181 : Int) * 10193188320880094538875183604566946523430873967367 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH4)) = q11EdgeS003G026082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 3 2 q11EdgeS003G026082P01LogH4 q11EdgeS003G026082P01LogH3 q11EdgeS003G026082P01LogH4_exact hBridge32
theorem q11EdgeS003G026082P01LogH2_exact : hsum (q11EdgeS003G026082P01LogY ^ 2) 2 4 = q11EdgeS003G026082P01LogH2 := by
  have hBridge1 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt2 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge6 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge8 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P01LogH2 = N3.frac (12300317199905865273165467062778609522276565995451620059430693564555229472) (61501549289590973452640072243411247925524672640692169211429231951198659235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P01LogH3 = N3.frac (1456170706565947716193488009727249338005735794181) (10193188320880094538875183604566946523430873967367) := rfl
  have hInt19 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10193188320880094538875183604566946523430873967367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12300309857918194690528014448682249585104934528138433842285846390239731847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008396561952145025 : Int) * (1456170706565947716193488009727249338005735794181 : Int) * (12300309857918194690528014448682249585104934528138433842285846390239731847 : Int) = (1468397534116527490522819271987434326293462637243428969434863099525 : Int) * 1206718591936714875469441 * 10193188320880094538875183604566946523430873967367 := rfl
  have hBridge23 : ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH3) = N3.frac (1468397534116527490522819271987434326293462637243428969434863099525) (12300309857918194690528014448682249585104934528138433842285846390239731847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12300309857918194690528014448682249585104934528138433842285846390239731847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61501549289590973452640072243411247925524672640692169211429231951198659235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12300309857918194690528014448682249585104934528138433842285846390239731847 + (1468397534116527490522819271987434326293462637243428969434863099525 : Int) * 5) * (61501549289590973452640072243411247925524672640692169211429231951198659235 : Int) = (12300317199905865273165467062778609522276565995451620059430693564555229472 : Int) * 5 * 12300309857918194690528014448682249585104934528138433842285846390239731847 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH3)) = N3.frac (12300317199905865273165467062778609522276565995451620059430693564555229472) (61501549289590973452640072243411247925524672640692169211429231951198659235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61501549289590973452640072243411247925524672640692169211429231951198659235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61501549289590973452640072243411247925524672640692169211429231951198659235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12300317199905865273165467062778609522276565995451620059430693564555229472 : Int) * 61501549289590973452640072243411247925524672640692169211429231951198659235 = (12300317199905865273165467062778609522276565995451620059430693564555229472 : Int) * 61501549289590973452640072243411247925524672640692169211429231951198659235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH3)) = q11EdgeS003G026082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 2 3 q11EdgeS003G026082P01LogH3 q11EdgeS003G026082P01LogH2 q11EdgeS003G026082P01LogH3_exact hBridge32
theorem q11EdgeS003G026082P01LogH1_exact : hsum (q11EdgeS003G026082P01LogY ^ 2) 1 5 = q11EdgeS003G026082P01LogH1 := by
  have hBridge1 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt2 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge6 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge8 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P01LogH1 = N3.frac (14843020034290882490558961702325668935751757497511339528728093261544721875367251582230976981893607) (44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P01LogH2 = N3.frac (12300317199905865273165467062778609522276565995451620059430693564555229472) (61501549289590973452640072243411247925524672640692169211429231951198659235) := rfl
  have hInt19 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61501549289590973452640072243411247925524672640692169211429231951198659235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14843012592132337307013025901316073998059910146576675274999515384368916203688789229376654082987527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008396561952145025 : Int) * (12300317199905865273165467062778609522276565995451620059430693564555229472 : Int) * (14843012592132337307013025901316073998059910146576675274999515384368916203688789229376654082987527 : Int) = (2480719515061181978600336531645897282450311554751242859292391935223892820784284774299635360 : Int) * 1206718591936714875469441 * 61501549289590973452640072243411247925524672640692169211429231951198659235 := rfl
  have hBridge23 : ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH2) = N3.frac (2480719515061181978600336531645897282450311554751242859292391935223892820784284774299635360) (14843012592132337307013025901316073998059910146576675274999515384368916203688789229376654082987527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14843012592132337307013025901316073998059910146576675274999515384368916203688789229376654082987527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14843012592132337307013025901316073998059910146576675274999515384368916203688789229376654082987527 + (2480719515061181978600336531645897282450311554751242859292391935223892820784284774299635360 : Int) * 3) * (44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581 : Int) = (14843020034290882490558961702325668935751757497511339528728093261544721875367251582230976981893607 : Int) * 3 * 14843012592132337307013025901316073998059910146576675274999515384368916203688789229376654082987527 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH2)) = N3.frac (14843020034290882490558961702325668935751757497511339528728093261544721875367251582230976981893607) (44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14843020034290882490558961702325668935751757497511339528728093261544721875367251582230976981893607 : Int) * 44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581 = (14843020034290882490558961702325668935751757497511339528728093261544721875367251582230976981893607 : Int) * 44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH2)) = q11EdgeS003G026082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 1 4 q11EdgeS003G026082P01LogH2 q11EdgeS003G026082P01LogH1 q11EdgeS003G026082P01LogH2_exact hBridge32
theorem q11EdgeS003G026082P01LogH0_exact : hsum (q11EdgeS003G026082P01LogY ^ 2) 0 6 = q11EdgeS003G026082P01LogH0 := by
  have hBridge1 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt2 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge6 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge8 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P01LogH0 = N3.frac (17911344244493652974397966285930749132600178945559706186990788912444932146036379717759337684498052799331397478082534114132) (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P01LogH1 = N3.frac (14843020034290882490558961702325668935751757497511339528728093261544721875367251582230976981893607) (44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581) := rfl
  have hInt19 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1008396561952145025 : Int) * (14843020034290882490558961702325668935751757497511339528728093261544721875367251582230976981893607 : Int) * (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 : Int) = (4989216790521911886253388371533745036957172939056493791844880587464423221179212618727708179385425233628346661451725 : Int) * 1206718591936714875469441 * 44529037776397011921039077703948221994179730439730025824998546153106748611066367688129962248962581 := rfl
  have hBridge23 : ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH1) = N3.frac (4989216790521911886253388371533745036957172939056493791844880587464423221179212618727708179385425233628346661451725) (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 + (4989216790521911886253388371533745036957172939056493791844880587464423221179212618727708179385425233628346661451725 : Int) * 1) * (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 : Int) = (17911344244493652974397966285930749132600178945559706186990788912444932146036379717759337684498052799331397478082534114132 : Int) * 1 * 17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH1)) = N3.frac (17911344244493652974397966285930749132600178945559706186990788912444932146036379717759337684498052799331397478082534114132) (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17911344244493652974397966285930749132600178945559706186990788912444932146036379717759337684498052799331397478082534114132 : Int) * 17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 = (17911344244493652974397966285930749132600178945559706186990788912444932146036379717759337684498052799331397478082534114132 : Int) * 17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P01LogY ^ 2) * q11EdgeS003G026082P01LogH1)) = q11EdgeS003G026082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 0 5 q11EdgeS003G026082P01LogH1 q11EdgeS003G026082P01LogH0 q11EdgeS003G026082P01LogH1_exact hBridge32
theorem q11EdgeS003G026082P01LogP0_exact : (q11EdgeS003G026082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P01LogP0 := by
  have hBridge1 : q11EdgeS003G026082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082P01LogP1_exact : (q11EdgeS003G026082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P01LogP1 := by
  have hBridge1 : q11EdgeS003G026082P01LogP1 = N3.frac (1008396561952145025) (1206718591936714875469441) := rfl
  have hBridge2 : q11EdgeS003G026082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt4 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge8 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge10 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1008396561952145025 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1 * 1206718591936714875469441 := rfl
  have hBridge15 : (q11EdgeS003G026082P01LogP0 * (q11EdgeS003G026082P01LogY ^ 2)) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1008396561952145025 : Int) * 1206718591936714875469441 = (1008396561952145025 : Int) * 1206718591936714875469441 := rfl
  have hBridge19 : (q11EdgeS003G026082P01LogP0 * (q11EdgeS003G026082P01LogY ^ 2)) = q11EdgeS003G026082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 0 q11EdgeS003G026082P01LogP0 q11EdgeS003G026082P01LogP1 q11EdgeS003G026082P01LogP0_exact hBridge19
theorem q11EdgeS003G026082P01LogP2_exact : (q11EdgeS003G026082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P01LogP2 := by
  have hBridge1 : q11EdgeS003G026082P01LogP2 = N3.frac (1016863626156906259473098198632250625) (1456169760125727791267883372080992360490124852481) := rfl
  have hBridge2 : q11EdgeS003G026082P01LogP1 = N3.frac (1008396561952145025) (1206718591936714875469441) := rfl
  have hBridge3 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt4 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge8 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge10 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge9.trans hBridge8
  have hInt11 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1456169760125727791267883372080992360490124852481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1008396561952145025 : Int) * (1008396561952145025 : Int) * (1456169760125727791267883372080992360490124852481 : Int) = (1016863626156906259473098198632250625 : Int) * 1206718591936714875469441 * 1206718591936714875469441 := rfl
  have hBridge15 : (q11EdgeS003G026082P01LogP1 * (q11EdgeS003G026082P01LogY ^ 2)) = N3.frac (1016863626156906259473098198632250625) (1456169760125727791267883372080992360490124852481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1456169760125727791267883372080992360490124852481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1456169760125727791267883372080992360490124852481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016863626156906259473098198632250625 : Int) * 1456169760125727791267883372080992360490124852481 = (1016863626156906259473098198632250625 : Int) * 1456169760125727791267883372080992360490124852481 := rfl
  have hBridge19 : (q11EdgeS003G026082P01LogP1 * (q11EdgeS003G026082P01LogY ^ 2)) = q11EdgeS003G026082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 1 q11EdgeS003G026082P01LogP1 q11EdgeS003G026082P01LogP2 q11EdgeS003G026082P01LogP1_exact hBridge19
theorem q11EdgeS003G026082P01LogP3_exact : (q11EdgeS003G026082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P01LogP3 := by
  have hBridge1 : q11EdgeS003G026082P01LogP3 = N3.frac (1025401784590815561200804059864726005104259862146890625) (1757187122559742098646859206954607083586419218305490548897978055748533121) := rfl
  have hBridge2 : q11EdgeS003G026082P01LogP2 = N3.frac (1016863626156906259473098198632250625) (1456169760125727791267883372080992360490124852481) := rfl
  have hBridge3 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt4 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge8 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge10 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge9.trans hBridge8
  have hInt11 : (1456169760125727791267883372080992360490124852481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1757187122559742098646859206954607083586419218305490548897978055748533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1016863626156906259473098198632250625 : Int) * (1008396561952145025 : Int) * (1757187122559742098646859206954607083586419218305490548897978055748533121 : Int) = (1025401784590815561200804059864726005104259862146890625 : Int) * 1456169760125727791267883372080992360490124852481 * 1206718591936714875469441 := rfl
  have hBridge15 : (q11EdgeS003G026082P01LogP2 * (q11EdgeS003G026082P01LogY ^ 2)) = N3.frac (1025401784590815561200804059864726005104259862146890625) (1757187122559742098646859206954607083586419218305490548897978055748533121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1757187122559742098646859206954607083586419218305490548897978055748533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1757187122559742098646859206954607083586419218305490548897978055748533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025401784590815561200804059864726005104259862146890625 : Int) * 1757187122559742098646859206954607083586419218305490548897978055748533121 = (1025401784590815561200804059864726005104259862146890625 : Int) * 1757187122559742098646859206954607083586419218305490548897978055748533121 := rfl
  have hBridge19 : (q11EdgeS003G026082P01LogP2 * (q11EdgeS003G026082P01LogY ^ 2)) = q11EdgeS003G026082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 2 q11EdgeS003G026082P01LogP2 q11EdgeS003G026082P01LogP3 q11EdgeS003G026082P01LogP2_exact hBridge19
theorem q11EdgeS003G026082P01LogP4_exact : (q11EdgeS003G026082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P01LogP4 := by
  have hBridge1 : q11EdgeS003G026082P01LogP4 = N3.frac (1034011634200972411924442541692356440354405130187404217143488352812890625) (2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361) := rfl
  have hBridge2 : q11EdgeS003G026082P01LogP3 = N3.frac (1025401784590815561200804059864726005104259862146890625) (1757187122559742098646859206954607083586419218305490548897978055748533121) := rfl
  have hBridge3 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt4 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge8 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge10 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge9.trans hBridge8
  have hInt11 : (1757187122559742098646859206954607083586419218305490548897978055748533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1025401784590815561200804059864726005104259862146890625 : Int) * (1008396561952145025 : Int) * (2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361 : Int) = (1034011634200972411924442541692356440354405130187404217143488352812890625 : Int) * 1757187122559742098646859206954607083586419218305490548897978055748533121 * 1206718591936714875469441 := rfl
  have hBridge15 : (q11EdgeS003G026082P01LogP3 * (q11EdgeS003G026082P01LogY ^ 2)) = N3.frac (1034011634200972411924442541692356440354405130187404217143488352812890625) (2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034011634200972411924442541692356440354405130187404217143488352812890625 : Int) * 2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361 = (1034011634200972411924442541692356440354405130187404217143488352812890625 : Int) * 2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361 := rfl
  have hBridge19 : (q11EdgeS003G026082P01LogP3 * (q11EdgeS003G026082P01LogY ^ 2)) = q11EdgeS003G026082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 3 q11EdgeS003G026082P01LogP3 q11EdgeS003G026082P01LogP4 q11EdgeS003G026082P01LogP3_exact hBridge19
theorem q11EdgeS003G026082P01LogP5_exact : (q11EdgeS003G026082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P01LogP5 := by
  have hBridge1 : q11EdgeS003G026082P01LogP5 = N3.frac (1042693776946779596337058983060779996410316019691891779626805141537265728995379189462890625) (2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201) := rfl
  have hBridge2 : q11EdgeS003G026082P01LogP4 = N3.frac (1034011634200972411924442541692356440354405130187404217143488352812890625) (2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361) := rfl
  have hBridge3 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt4 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge8 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge10 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge9.trans hBridge8
  have hInt11 : (2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1034011634200972411924442541692356440354405130187404217143488352812890625 : Int) * (1008396561952145025 : Int) * (2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201 : Int) = (1042693776946779596337058983060779996410316019691891779626805141537265728995379189462890625 : Int) * 2120430370304619615287575128759439142579987163796667896428502197766988029098398461339522011855361 * 1206718591936714875469441 := rfl
  have hBridge15 : (q11EdgeS003G026082P01LogP4 * (q11EdgeS003G026082P01LogY ^ 2)) = N3.frac (1042693776946779596337058983060779996410316019691891779626805141537265728995379189462890625) (2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1042693776946779596337058983060779996410316019691891779626805141537265728995379189462890625 : Int) * 2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201 = (1042693776946779596337058983060779996410316019691891779626805141537265728995379189462890625 : Int) * 2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201 := rfl
  have hBridge19 : (q11EdgeS003G026082P01LogP4 * (q11EdgeS003G026082P01LogY ^ 2)) = q11EdgeS003G026082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 4 q11EdgeS003G026082P01LogP4 q11EdgeS003G026082P01LogP5 q11EdgeS003G026082P01LogP4_exact hBridge19
theorem q11EdgeS003G026082P01LogP6_exact : (q11EdgeS003G026082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P01LogP6 := by
  have hBridge1 : q11EdgeS003G026082P01LogP6 = N3.frac (1051448819842029317289594357796486736210635965382112206987276958953355886621226775511294886604764355712890625) (3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641) := rfl
  have hBridge2 : q11EdgeS003G026082P01LogP5 = N3.frac (1042693776946779596337058983060779996410316019691891779626805141537265728995379189462890625) (2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201) := rfl
  have hBridge3 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hInt4 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge8 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge10 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge9.trans hBridge8
  have hInt11 : (2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1042693776946779596337058983060779996410316019691891779626805141537265728995379189462890625 : Int) * (1008396561952145025 : Int) * (3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641 : Int) = (1051448819842029317289594357796486736210635965382112206987276958953355886621226775511294886604764355712890625 : Int) * 2558762750753837493212297147506053942693591712626681018642428152509192097373308362649531279541410487700880549962267523201 * 1206718591936714875469441 := rfl
  have hBridge15 : (q11EdgeS003G026082P01LogP5 * (q11EdgeS003G026082P01LogY ^ 2)) = N3.frac (1051448819842029317289594357796486736210635965382112206987276958953355886621226775511294886604764355712890625) (3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1051448819842029317289594357796486736210635965382112206987276958953355886621226775511294886604764355712890625 : Int) * 3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641 = (1051448819842029317289594357796486736210635965382112206987276958953355886621226775511294886604764355712890625 : Int) * 3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641 := rfl
  have hBridge19 : (q11EdgeS003G026082P01LogP5 * (q11EdgeS003G026082P01LogY ^ 2)) = q11EdgeS003G026082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01LogY ^ 2) 5 q11EdgeS003G026082P01LogP5 q11EdgeS003G026082P01LogP6 q11EdgeS003G026082P01LogP5_exact hBridge19
def q11EdgeS003G026082P01LogPositive : QI := ⟨((761118277031 : Rat) / 549755813888), ((95139784629 : Rat) / 68719476736)⟩
theorem q11EdgeS003G026082P01LogPositive_exact : logPos q11EdgeS003G026082P01LogArgument q11EdgeS003G026082P01LogK = q11EdgeS003G026082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082P01LogArgument q11EdgeS003G026082P01LogK q11EdgeS003G026082P01LogDown q11EdgeS003G026082P01LogUp q11EdgeS003G026082P01LogY q11EdgeS003G026082P01LogH0 q11EdgeS003G026082P01LogP6 q11EdgeS003G026082P01LogPositive
    q11EdgeS003G026082P01LogDown_exact q11EdgeS003G026082P01LogUp_exact q11EdgeS003G026082P01LogY_exact q11EdgeS003G026082P01LogH0_exact q11EdgeS003G026082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P01LogDown = N3.frac (548751624383) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G026082P01LogUp = N3.frac (1097503248767) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082P01LogY = N3.frac (-1004189505) (1098507438271) := rfl
  have hBridge7 : q11EdgeS003G026082P01LogH0 = N3.frac (17911344244493652974397966285930749132600178945559706186990788912444932146036379717759337684498052799331397478082534114132) (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407) := rfl
  have hBridge8 : q11EdgeS003G026082P01LogP6 = N3.frac (1051448819842029317289594357796486736210635965382112206987276958953355886621226775511294886604764355712890625) (3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (548751624383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548751624382 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1098507438271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1098507438270 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1004189505 : Int) * 1 < (0 : Int) * 1098507438271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004189504 rfl
  have hBridge16 : q11EdgeS003G026082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G026082P01LogY) = N3.frac (1004189505) (1098507438271) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1004189505) (1098507438271))
  have hInt18 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1004189505 : Int) * (17911344244493652974397966285930749132600178945559706186990788912444932146036379717759337684498052799331397478082534114132 : Int) * (19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297 : Int) = (-17986383910762680356002471437675487435744953058253023303859717757547564751486859860768789018523945814024460364473948281215826584660 : Int) * 1098507438271 * 17911339255276862452486080032542377598855141988386767130496997067564344681613158538546718956789873413906163849735872662407 := rfl
  have hBridge22 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogH0) = N3.frac (-17986383910762680356002471437675487435744953058253023303859717757547564751486859860768789018523945814024460364473948281215826584660) (19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17986383910762680356002471437675487435744953058253023303859717757547564751486859860768789018523945814024460364473948281215826584660 : Int) * (19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297 : Int) = (-35972767821525360712004942875350974871489906116506046607719435515095129502973719721537578037047891628048920728947896562431653169320 : Int) * 1 * 19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogH0)) = N3.frac (-35972767821525360712004942875350974871489906116506046607719435515095129502973719721537578037047891628048920728947896562431653169320) (19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3391868649381567998648690993679474101224134453919193151490722731774894844405880729205324947608096687166358084369509060064060127406732825216928408451681931711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1004189505 : Int) * (1051448819842029317289594357796486736210635965382112206987276958953355886621226775511294886604764355712890625 : Int) * (3391868649381567998648690993679474101224134453919193151490722731774894844405880729205324947608096687166358084369509060064060127406732825216928408451681931711 : Int) = (1055853869930001598324525699806446906374424105812260392989011190709275765875005838193433334088669449004971558837890625 : Int) * 1098507438271 * 3087706583689786099080340465413127075337269602086019821128795452224321922937302394569053431097371602265810402419391211266796273757621143234000641 := rfl
  have hBridge32 : ((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) = N3.frac (1055853869930001598324525699806446906374424105812260392989011190709275765875005838193433334088669449004971558837890625) (3391868649381567998648690993679474101224134453919193151490722731774894844405880729205324947608096687166358084369509060064060127406732825216928408451681931711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1098507438271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1004189505 : Int) * (-1004189505 : Int) * (1206718591936714875469441 : Int) = (1008396561952145025 : Int) * 1098507438271 * 1098507438271 := rfl
  have hBridge37 : (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) = N3.frac (1008396561952145025) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G026082P01LogY ^ 2) = (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogY) := pow_two q11EdgeS003G026082P01LogY
  have hBridge39 : (q11EdgeS003G026082P01LogY ^ 2) = N3.frac (1008396561952145025) (1206718591936714875469441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1206718591936714875469441 - (1008396561952145025 : Int) * 1) * (1206718591936714875469441 : Int) = (1206717583540152923324416 : Int) * 1 * 1206718591936714875469441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2)) = N3.frac (1206717583540152923324416) (1206718591936714875469441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3391868649381567998648690993679474101224134453919193151490722731774894844405880729205324947608096687166358084369509060064060127406732825216928408451681931711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1206718591936714875469441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3391865814960429976590685543725619434377043100252332871461791896116751054800384441329514743335201915931073322063769277876600845988267076112620653273400999936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1206717583540152923324416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1055853869930001598324525699806446906374424105812260392989011190709275765875005838193433334088669449004971558837890625 : Int) * 1206718591936714875469441 * (3391865814960429976590685543725619434377043100252332871461791896116751054800384441329514743335201915931073322063769277876600845988267076112620653273400999936 : Int) = (1055853869930001598324525699806446906374424105812260392989011190709275765875005838193433334088669449004971558837890625 : Int) * 3391868649381567998648690993679474101224134453919193151490722731774894844405880729205324947608096687166358084369509060064060127406732825216928408451681931711 * (1206717583540152923324416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) / ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2))) = N3.frac (1055853869930001598324525699806446906374424105812260392989011190709275765875005838193433334088669449004971558837890625) (3391865814960429976590685543725619434377043100252332871461791896116751054800384441329514743335201915931073322063769277876600845988267076112620653273400999936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3391865814960429976590685543725619434377043100252332871461791896116751054800384441329514743335201915931073322063769277876600845988267076112620653273400999936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1695932907480214988295342771862809717188521550126166435730895948058375527400192220664757371667600957965536661031884638938300422994133538056310326636700499968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1055853869930001598324525699806446906374424105812260392989011190709275765875005838193433334088669449004971558837890625 : Int) * (1695932907480214988295342771862809717188521550126166435730895948058375527400192220664757371667600957965536661031884638938300422994133538056310326636700499968 : Int) = (1055853869930001598324525699806446906374424105812260392989011190709275765875005838193433334088669449004971558837890625 : Int) * 1 * 3391865814960429976590685543725619434377043100252332871461791896116751054800384441329514743335201915931073322063769277876600845988267076112620653273400999936 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) / ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2)))) = N3.frac (1055853869930001598324525699806446906374424105812260392989011190709275765875005838193433334088669449004971558837890625) (1695932907480214988295342771862809717188521550126166435730895948058375527400192220664757371667600957965536661031884638938300422994133538056310326636700499968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G026082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G026082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G026082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G026082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1097503248767 : Int) * 549755813888 - (548751624383 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G026082P01LogUp - q11EdgeS003G026082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1097503248766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (548751624383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1097503248766 : Int) = (1 : Int) * 1099511627776 * (548751624383 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G026082P01LogUp - q11EdgeS003G026082P01LogDown) / q11EdgeS003G026082P01LogDown) = N3.frac (1) (1097503248766) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1695932907480214988295342771862809717188521550126166435730895948058375527400192220664757371667600957965536661031884638938300422994133538056310326636700499968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-35972767821525360712004942875350974871489906116506046607719435515095129502973719721537578037047891628048920728947896562431653169320 : Int) * 1695932907480214988295342771862809717188521550126166435730895948058375527400192220664757371667600957965536661031884638938300422994133538056310326636700499968 - (1055853869930001598324525699806446906374424105812260392989011190709275765875005838193433334088669449004971558837890625 : Int) * 19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297) * (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 : Int) = (-21704485729421027175230585551701700596857319286205899680815747584608262225910464536212399073497231999404672610194733868300607751259481348978920470334292935 : Int) * 19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297 * 1695932907480214988295342771862809717188521550126166435730895948058375527400192220664757371667600957965536661031884638938300422994133538056310326636700499968 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) / ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2))))) = N3.frac (-21704485729421027175230585551701700596857319286205899680815747584608262225910464536212399073497231999404672610194733868300607751259481348978920470334292935) (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G026082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-21704485729421027175230585551701700596857319286205899680815747584608262225910464536212399073497231999404672610194733868300607751259481348978920470334292935 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776) * (5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000 : Int) = (7837167310530167291005424081193729074972045923418054726663041748811681945373045985883009190988869904512019151626258832370135742219350514921621730190173263797838421342642317 : Int) * 11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) / ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2))))) + ((q11EdgeS003G026082P01LogK : Rat) * L2.lo)) = N3.frac (7837167310530167291005424081193729074972045923418054726663041748811681945373045985883009190988869904512019151626258832370135742219350514921621730190173263797838421342642317) (5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1695932907480214988295342771862809717188521550126166435730895948058375527400192220664757371667600957965536661031884638938300422994133538056310326636700499968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-35972767821525360712004942875350974871489906116506046607719435515095129502973719721537578037047891628048920728947896562431653169320 : Int) * 1695932907480214988295342771862809717188521550126166435730895948058375527400192220664757371667600957965536661031884638938300422994133538056310326636700499968 + (1055853869930001598324525699806446906374424105812260392989011190709275765875005838193433334088669449004971558837890625 : Int) * 19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297) * (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 : Int) = (-21704485729421027175230585551701700582075365107185877304272387787318005536668527054840753571651075329474811887944652133592541074018109062909318646603824185 : Int) * 19675739401316987091538910231834811531365938088078716792477681807748307381657733901983946448475437385544429318150140858353373974778297 * 1695932907480214988295342771862809717188521550126166435730895948058375527400192220664757371667600957965536661031884638938300422994133538056310326636700499968 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) / ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2))))) = N3.frac (-21704485729421027175230585551701700582075365107185877304272387787318005536668527054840753571651075329474811887944652133592541074018109062909318646603824185) (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1097503248766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21704485729421027175230585551701700582075365107185877304272387787318005536668527054840753571651075329474811887944652133592541074018109062909318646603824185 : Int) * 1097503248766 + (1 : Int) * 11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776) * (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 : Int) = (-21704485718604175046811375454112737029152447526188708370300054206858784778374365185583107827716160831782990751277891547808421495852207029894238395010235449 : Int) * 11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 * 1097503248766 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) / ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2))))) + ((q11EdgeS003G026082P01LogUp - q11EdgeS003G026082P01LogDown) / q11EdgeS003G026082P01LogDown)) = N3.frac (-21704485718604175046811375454112737029152447526188708370300054206858784778374365185583107827716160831782990751277891547808421495852207029894238395010235449) (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G026082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-21704485718604175046811375454112737029152447526188708370300054206858784778374365185583107827716160831782990751277891547808421495852207029894238395010235449 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776) * (5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000 : Int) = (7837167310535325168046364495051337857456024037816103379002574121801105605435725583081231612935101633188304077593600854184486680782627597014012214045059283990360634598006643 : Int) * 11871530352361504918067399403039668020319650850883165050116271636408628691801345544653301601673206705758756627223192472568102960958934766394172286456903499776 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) / ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2))))) + ((q11EdgeS003G026082P01LogUp - q11EdgeS003G026082P01LogDown) / q11EdgeS003G026082P01LogDown)) + ((q11EdgeS003G026082P01LogK : Rat) * L2.hi)) = N3.frac (7837167310535325168046364495051337857456024037816103379002574121801105605435725583081231612935101633188304077593600854184486680782627597014012214045059283990360634598006643) (5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1522236554062 : Int) * 5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000 ≤ (7837167310530167291005424081193729074972045923418054726663041748811681945373045985883009190988869904512019151626258832370135742219350514921621730190173263797838421342642317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1361701993152928539253021224374341772640363454383520900552424327838100867121394778871727274241855552014305232637578742526810168153824507444021144146118440682793405610196992 rfl
  have hInt115 : (7837167310530167291005424081193729074972045923418054726663041748811681945373045985883009190988869904512019151626258832370135742219350514921621730190173263797838421342642317 : Int) * 1099511627776 < ((1522236554062 : Int)+1) * 5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4299084803589274657304691045904430591174777675531318391075589109627866641099919434238863470574546266146112623208441227684267980191614815215553501114169559317206594389803007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) / ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2))))) + ((q11EdgeS003G026082P01LogK : Rat) * L2.lo))) = N3.frac (1522236554062) 1099511627776 := root129_rdn_cert (1522236554062 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1522236554064 : Int)-1) * 5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000 < (7837167310535325168046364495051337857456024037816103379002574121801105605435725583081231612935101633188304077593600854184486680782627597014012214045059283990360634598006643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1372060977563577977097848866047862610582838456351031669173594597976659462661624653563490475585870452577765198015460108937887328128226111082421931712334040126627449791315967 rfl
  have hInt119 : (7837167310535325168046364495051337857456024037816103379002574121801105605435725583081231612935101633188304077593600854184486680782627597014012214045059283990360634598006643 : Int) * 1099511627776 ≤ (1522236554064 : Int) * 5660786796742203196557712270278772363815141129914839291628013437465967508221314213110590744816401818160417855846019970211078148345439322659574645260288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4288725819178625219459863404230909753232302673563807622454418839489308045559689559547100269230531365582652657830559861273190820217213211577152713547953959873372550208684032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) / ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2))))) + ((q11EdgeS003G026082P01LogUp - q11EdgeS003G026082P01LogDown) / q11EdgeS003G026082P01LogDown)) + ((q11EdgeS003G026082P01LogK : Rat) * L2.hi))) = N3.frac (1522236554064) 1099511627776 := root129_rup_cert (1522236554064 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G026082P01LogPositive.lo = N3.frac (761118277031) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G026082P01LogPositive.hi = N3.frac (95139784629) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1522236554062 : Int) * 549755813888 = (761118277031 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) / ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2))))) + ((q11EdgeS003G026082P01LogK : Rat) * L2.lo))) = q11EdgeS003G026082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1522236554064 : Int) * 68719476736 = (95139784629 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G026082P01LogY * q11EdgeS003G026082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P01LogY) * q11EdgeS003G026082P01LogP6) / ((1 : Rat) - (q11EdgeS003G026082P01LogY ^ 2))))) + ((q11EdgeS003G026082P01LogUp - q11EdgeS003G026082P01LogDown) / q11EdgeS003G026082P01LogDown)) + ((q11EdgeS003G026082P01LogK : Rat) * L2.hi))) = q11EdgeS003G026082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G026082P01LogValue : QI := ⟨((761118277031 : Rat) / 549755813888), ((95139784629 : Rat) / 68719476736)⟩
theorem q11EdgeS003G026082P01LogValue_exact : logI q11EdgeS003G026082P01LogArgument = q11EdgeS003G026082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082P01LogArgument q11EdgeS003G026082P01LogK q11EdgeS003G026082P01LogPositive q11EdgeS003G026082P01LogValue q11EdgeS003G026082P01LogK_exact q11EdgeS003G026082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P01LogArgument = N3.frac (102795219237110233627559983672910983241489) (25745832405963674192819587652500506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25745832405963674192819587652500506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25745832405963674192819587652500506249999 rfl
  have hInt7 : (0 : Int) * 25745832405963674192819587652500506250000 < (102795219237110233627559983672910983241489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102795219237110233627559983672910983241488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P01LogPositive.lo = N3.frac (761118277031) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G026082P01LogPositive.hi = N3.frac (95139784629) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G026082P01LogValue.lo = N3.frac (761118277031) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G026082P01LogValue.hi = N3.frac (95139784629) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (761118277031 : Int) * 549755813888 = (761118277031 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G026082P01LogPositive.lo = q11EdgeS003G026082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (95139784629 : Int) * 68719476736 = (95139784629 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G026082P01LogPositive.hi = q11EdgeS003G026082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082P01AtanMagnitude : Rat := ((315197742461628380567 : Rat) / 58699253693750000000)
def q11EdgeS003G026082P01AtanReduced : Rat := ((58699253693750000000 : Rat) / 315197742461628380567)
def q11EdgeS003G026082P01AtanRatio : Rat := ((-80400727686628380567 : Rat) / 1319490223540263522268)
def q11EdgeS003G026082P01AtanDown : Rat := ((-4187295849 : Rat) / 68719476736)
def q11EdgeS003G026082P01AtanUp : Rat := ((-66996733583 : Rat) / 1099511627776)
def q11EdgeS003G026082P01AtanIndex : Nat := 1
theorem q11EdgeS003G026082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082P01AtanArgument = q11EdgeS003G026082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082P01AtanArgument = N3.frac (315197742461628380567) (58699253693750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58699253693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58699253693749999999 rfl
  have hInt5 : (0 : Int) * 58699253693750000000 ≤ (315197742461628380567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315197742461628380567 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082P01AtanMagnitude = N3.frac (315197742461628380567) (58699253693750000000) := rfl
  have hInt8 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315197742461628380567 : Int) * 58699253693750000000 = (315197742461628380567 : Int) * 58699253693750000000 := rfl
  have hBridge11 : q11EdgeS003G026082P01AtanArgument = q11EdgeS003G026082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082P01AtanMagnitude = q11EdgeS003G026082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G026082P01AtanMagnitude = N3.frac (315197742461628380567) (58699253693750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58699253693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58699253693749999999 rfl
  have hInt5 : (1 : Int) * 58699253693750000000 < (315197742461628380567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256498488767878380566 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (315197742461628380567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315197742461628380567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 58699253693750000000 * (315197742461628380567 : Int) = (58699253693750000000 : Int) * 1 * (315197742461628380567 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082P01AtanMagnitude) = N3.frac (58699253693750000000) (315197742461628380567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082P01AtanReduced = N3.frac (58699253693750000000) (315197742461628380567) := rfl
  have hInt14 : (315197742461628380567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315197742461628380567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (58699253693750000000 : Int) * 315197742461628380567 = (58699253693750000000 : Int) * 315197742461628380567 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082P01AtanMagnitude) = q11EdgeS003G026082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082P01AtanIndex_exact : atIdx q11EdgeS003G026082P01AtanReduced = q11EdgeS003G026082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G026082P01AtanReduced = N3.frac (58699253693750000000) (315197742461628380567) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (315197742461628380567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315197742461628380566 rfl
  have hInt12 : (1 : Int) * 315197742461628380567 ≤ (58699253693750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154396287088371619433 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (315197742461628380567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315197742461628380566 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (58699253693750000000 : Int) * 8 < (3 : Int) * 315197742461628380567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475999197834885141700 rfl
  have hBridge25 : q11EdgeS003G026082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G026082P01AtanIndex]
theorem q11EdgeS003G026082P01AtanRatio_exact : (q11EdgeS003G026082P01AtanReduced - (q11EdgeS003G026082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082P01AtanReduced * ((q11EdgeS003G026082P01AtanIndex : Rat) / 4)) = q11EdgeS003G026082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G026082P01AtanReduced = N3.frac (58699253693750000000) (315197742461628380567) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G026082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G026082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (315197742461628380567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1260790969846513522268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((58699253693750000000 : Int) * 4 - (1 : Int) * 315197742461628380567) * (1260790969846513522268 : Int) = (-80400727686628380567 : Int) * 315197742461628380567 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082P01AtanReduced - ((q11EdgeS003G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-80400727686628380567) (1260790969846513522268) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (315197742461628380567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (315197742461628380567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58699253693750000000 : Int) * (1 : Int) * (315197742461628380567 : Int) = (14674813423437500000 : Int) * 315197742461628380567 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082P01AtanReduced * ((q11EdgeS003G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (14674813423437500000) (315197742461628380567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (315197742461628380567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315197742461628380567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 315197742461628380567 + (14674813423437500000 : Int) * 1) * (315197742461628380567 : Int) = (329872555885065880567 : Int) * 1 * 315197742461628380567 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082P01AtanReduced * ((q11EdgeS003G026082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (329872555885065880567) (315197742461628380567) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1260790969846513522268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (315197742461628380567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1319490223540263522268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (329872555885065880567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-80400727686628380567 : Int) * 315197742461628380567 * (1319490223540263522268 : Int) = (-80400727686628380567 : Int) * 1260790969846513522268 * (329872555885065880567 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P01AtanReduced - ((q11EdgeS003G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P01AtanReduced * ((q11EdgeS003G026082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-80400727686628380567) (1319490223540263522268) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082P01AtanRatio = N3.frac (-80400727686628380567) (1319490223540263522268) := rfl
  have hInt35 : (1319490223540263522268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1319490223540263522268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-80400727686628380567 : Int) * 1319490223540263522268 = (-80400727686628380567 : Int) * 1319490223540263522268 := rfl
  have hBridge38 : ((q11EdgeS003G026082P01AtanReduced - ((q11EdgeS003G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P01AtanReduced * ((q11EdgeS003G026082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082P01AtanDown_exact : rdn q11EdgeS003G026082P01AtanRatio = q11EdgeS003G026082P01AtanDown := by
  have hBridge1 : q11EdgeS003G026082P01AtanRatio = N3.frac (-80400727686628380567) (1319490223540263522268) := rfl
  have hInt2 : 0 < (1319490223540263522268 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-66996733584 : Int) * 1319490223540263522268 ≤ (-80400727686628380567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119958952121671619520 rfl
  have hInt4 : (-80400727686628380567 : Int) * 1099511627776 < ((-66996733584 : Int)+1) * 1319490223540263522268 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1199531271418591902747 rfl
  have hBridge5 : (rdn q11EdgeS003G026082P01AtanRatio) = N3.frac (-66996733584) 1099511627776 := root129_rdn_cert (-66996733584 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66996733584 : Int) * 68719476736 = (-4187295849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082P01AtanRatio) = q11EdgeS003G026082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082P01AtanUp_exact : rup q11EdgeS003G026082P01AtanRatio = q11EdgeS003G026082P01AtanUp := by
  have hBridge1 : q11EdgeS003G026082P01AtanRatio = N3.frac (-80400727686628380567) (1319490223540263522268) := rfl
  have hInt2 : 0 < (1319490223540263522268 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-66996733583 : Int)-1) * 1319490223540263522268 < (-80400727686628380567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119958952121671619519 rfl
  have hInt4 : (-80400727686628380567 : Int) * 1099511627776 ≤ (-66996733583 : Int) * 1319490223540263522268 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1199531271418591902748 rfl
  have hBridge5 : (rup q11EdgeS003G026082P01AtanRatio) = N3.frac (-66996733583) 1099511627776 := root129_rup_cert (-66996733583 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P01AtanUp = N3.frac (-66996733583) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66996733583 : Int) * 1099511627776 = (-66996733583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082P01AtanRatio) = q11EdgeS003G026082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082P01AtanH0 : Rat := ((82097485537135890720032268210146314851546490966711969551692081112518825844237493430825142123361427336546318567 : Rat) / (35 * 2 ^ 360))
def q11EdgeS003G026082P01AtanH1 : Rat := ((17367639578161454275736423386622989698041449680628161621530350876243984857762614284583579 : Rat) / (105 * 2 ^ 288))
def q11EdgeS003G026082P01AtanH2 : Rat := ((735236625638280238622014211746544166135138864203063415349866059527 : Rat) / (35 * 2 ^ 216))
def q11EdgeS003G026082P01AtanH3 : Rat := ((22236541328167095376274926585531957783290645 : Rat) / (7 * 2 ^ 144))
def q11EdgeS003G026082P01AtanH4 : Rat := ((4708020935711147606677 : Rat) / (9 * 2 ^ 72))
def q11EdgeS003G026082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P01AtanP1 : Rat := ((17533446527052630801 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G026082P01AtanP2 : Rat := ((307421747117013960399016126255213901601 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G026082P01AtanP3 : Rat := ((5390162764329260539364232718570456197004902227794595812401 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G026082P01AtanP4 : Rat := ((94508130600477281272200976157363365210910001452483500621486571022404910363201 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G026082P01AtanP5 : Rat := ((1657053254255174850478990077347990737642406523435717516811961430346917050839065441431675469554001 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G026082P01AtanP6 : Rat := ((29053854625961655493979699368920354050786297534518826109795796337893649666651558352262149905716660739139205185384801 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G026082P01AtanH6_exact : hsum (-q11EdgeS003G026082P01AtanDown ^ 2) 6 0 = q11EdgeS003G026082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge8 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (-17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082P01AtanH5_exact : hsum (-q11EdgeS003G026082P01AtanDown ^ 2) 5 1 = q11EdgeS003G026082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge8 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (-17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17533446527052630801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH6)) = q11EdgeS003G026082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P01AtanDown ^ 2) 5 0 q11EdgeS003G026082P01AtanH6 q11EdgeS003G026082P01AtanH5 q11EdgeS003G026082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e59db62fc6818ea3 : q11EdgeS003G026082P01AtanH4 = N3.frac (4708020935711147606677) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanH4_exact : hsum (-q11EdgeS003G026082P01AtanDown ^ 2) 4 2 = q11EdgeS003G026082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge8 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (-17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P01AtanH4 = N3.frac (4708020935711147606677) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e59db62fc6818ea3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-17533446527052630801 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-1593949684277511891 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH5) = N3.frac (-1593949684277511891) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-1593949684277511891 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4708020935711147606677 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH5)) = N3.frac (4708020935711147606677) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4708020935711147606677 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4708020935711147606677 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH5)) = q11EdgeS003G026082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P01AtanDown ^ 2) 4 1 q11EdgeS003G026082P01AtanH5 q11EdgeS003G026082P01AtanH4 q11EdgeS003G026082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b05abda17332ce7 : q11EdgeS003G026082P01AtanH3 = N3.frac (22236541328167095376274926585531957783290645) (((7 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanH3_exact : hsum (-q11EdgeS003G026082P01AtanDown ^ 2) 3 3 = q11EdgeS003G026082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge8 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (-17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P01AtanH3 = N3.frac (22236541328167095376274926585531957783290645) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_5b05abda17332ce7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P01AtanH4 = N3.frac (4708020935711147606677) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e59db62fc6818ea3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-17533446527052630801 : Int) * (4708020935711147606677 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (-9171981480503966465827383873771960384253 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH4) = N3.frac (-9171981480503966465827383873771960384253) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 144 : Nat) : Int) + (-9171981480503966465827383873771960384253 : Int) * 7) * (((7 * 2 ^ 144 : Nat) : Int) : Int) = (22236541328167095376274926585531957783290645 : Int) * 7 * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH4)) = N3.frac (22236541328167095376274926585531957783290645) (((7 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (22236541328167095376274926585531957783290645 : Int) * ((7 * 2 ^ 144 : Nat) : Int) = (22236541328167095376274926585531957783290645 : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH4)) = q11EdgeS003G026082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P01AtanDown ^ 2) 3 2 q11EdgeS003G026082P01AtanH4 q11EdgeS003G026082P01AtanH3 q11EdgeS003G026082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_77d601eb26ebb40f : q11EdgeS003G026082P01AtanH2 = N3.frac (735236625638280238622014211746544166135138864203063415349866059527) (((35 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanH2_exact : hsum (-q11EdgeS003G026082P01AtanDown ^ 2) 2 4 = q11EdgeS003G026082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge8 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (-17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P01AtanH2 = N3.frac (735236625638280238622014211746544166135138864203063415349866059527) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_77d601eb26ebb40f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P01AtanH3 = N3.frac (22236541328167095376274926585531957783290645) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_5b05abda17332ce7
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-17533446527052630801 : Int) * (22236541328167095376274926585531957783290645 : Int) * (((7 * 2 ^ 216 : Nat) : Int) : Int) = (-389883208324013652682396407829772019425360720156072686062156645 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH3) = N3.frac (-389883208324013652682396407829772019425360720156072686062156645) (((7 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 216 : Nat) : Int) + (-389883208324013652682396407829772019425360720156072686062156645 : Int) * 5) * (((35 * 2 ^ 216 : Nat) : Int) : Int) = (735236625638280238622014211746544166135138864203063415349866059527 : Int) * 5 * ((7 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH3)) = N3.frac (735236625638280238622014211746544166135138864203063415349866059527) (((35 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (735236625638280238622014211746544166135138864203063415349866059527 : Int) * ((35 * 2 ^ 216 : Nat) : Int) = (735236625638280238622014211746544166135138864203063415349866059527 : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH3)) = q11EdgeS003G026082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P01AtanDown ^ 2) 2 3 q11EdgeS003G026082P01AtanH3 q11EdgeS003G026082P01AtanH2 q11EdgeS003G026082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d29044bfba06693 : q11EdgeS003G026082P01AtanH1 = N3.frac (17367639578161454275736423386622989698041449680628161621530350876243984857762614284583579) (((105 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanH1_exact : hsum (-q11EdgeS003G026082P01AtanDown ^ 2) 1 5 = q11EdgeS003G026082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge8 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (-17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P01AtanH1 = N3.frac (17367639578161454275736423386622989698041449680628161621530350876243984857762614284583579) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1d29044bfba06693
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P01AtanH2 = N3.frac (735236625638280238622014211746544166135138864203063415349866059527) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_77d601eb26ebb40f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-17533446527052630801 : Int) * (735236625638280238622014211746544166135138864203063415349866059527 : Int) * (((35 * 2 ^ 288 : Nat) : Int) : Int) = (-12891232060359399900651766171913235158171865759669496295296105005532512558684619691127 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH2) = N3.frac (-12891232060359399900651766171913235158171865759669496295296105005532512558684619691127) (((35 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 288 : Nat) : Int) + (-12891232060359399900651766171913235158171865759669496295296105005532512558684619691127 : Int) * 3) * (((105 * 2 ^ 288 : Nat) : Int) : Int) = (17367639578161454275736423386622989698041449680628161621530350876243984857762614284583579 : Int) * 3 * ((35 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH2)) = N3.frac (17367639578161454275736423386622989698041449680628161621530350876243984857762614284583579) (((105 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (17367639578161454275736423386622989698041449680628161621530350876243984857762614284583579 : Int) * ((105 * 2 ^ 288 : Nat) : Int) = (17367639578161454275736423386622989698041449680628161621530350876243984857762614284583579 : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH2)) = q11EdgeS003G026082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P01AtanDown ^ 2) 1 4 q11EdgeS003G026082P01AtanH2 q11EdgeS003G026082P01AtanH1 q11EdgeS003G026082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fbd33a77a7419e90 : q11EdgeS003G026082P01AtanH0 = N3.frac (82097485537135890720032268210146314851546490966711969551692081112518825844237493430825142123361427336546318567) (((35 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanH0_exact : hsum (-q11EdgeS003G026082P01AtanDown ^ 2) 0 6 = q11EdgeS003G026082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge8 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (-17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P01AtanH0 = N3.frac (82097485537135890720032268210146314851546490966711969551692081112518825844237493430825142123361427336546318567) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fbd33a77a7419e90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P01AtanH1 = N3.frac (17367639578161454275736423386622989698041449680628161621530350876243984857762614284583579) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1d29044bfba06693
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-17533446527052630801 : Int) * (17367639578161454275736423386622989698041449680628161621530350876243984857762614284583579 : Int) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (-101504859948272256099552677480481106602398245079225923063102891108490034773802090404322820105477269571405593 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH1) = N3.frac (-101504859948272256099552677480481106602398245079225923063102891108490034773802090404322820105477269571405593) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 360 : Nat) : Int) + (-101504859948272256099552677480481106602398245079225923063102891108490034773802090404322820105477269571405593 : Int) * 1) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (82097485537135890720032268210146314851546490966711969551692081112518825844237493430825142123361427336546318567 : Int) * 1 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH1)) = N3.frac (82097485537135890720032268210146314851546490966711969551692081112518825844237493430825142123361427336546318567) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (82097485537135890720032268210146314851546490966711969551692081112518825844237493430825142123361427336546318567 : Int) * ((35 * 2 ^ 360 : Nat) : Int) = (82097485537135890720032268210146314851546490966711969551692081112518825844237493430825142123361427336546318567 : Int) * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P01AtanDown ^ 2)) * q11EdgeS003G026082P01AtanH1)) = q11EdgeS003G026082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P01AtanDown ^ 2) 0 5 q11EdgeS003G026082P01AtanH1 q11EdgeS003G026082P01AtanH0 q11EdgeS003G026082P01AtanH1_exact hBridge33
theorem q11EdgeS003G026082P01AtanP0_exact : (q11EdgeS003G026082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G026082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d97b700f8ad678ee : q11EdgeS003G026082P01AtanP1 = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanP1_exact : (q11EdgeS003G026082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G026082P01AtanP1 = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d97b700f8ad678ee
  have hBridge2 : q11EdgeS003G026082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge10 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17533446527052630801 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P01AtanP0 * (q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17533446527052630801 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (17533446527052630801 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P01AtanP0 * (q11EdgeS003G026082P01AtanDown ^ 2)) = q11EdgeS003G026082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01AtanDown ^ 2) 0 q11EdgeS003G026082P01AtanP0 q11EdgeS003G026082P01AtanP1 q11EdgeS003G026082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0035531e275e894c : q11EdgeS003G026082P01AtanP2 = N3.frac (307421747117013960399016126255213901601) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanP2_exact : (q11EdgeS003G026082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G026082P01AtanP2 = N3.frac (307421747117013960399016126255213901601) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0035531e275e894c
  have hBridge2 : q11EdgeS003G026082P01AtanP1 = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d97b700f8ad678ee
  have hBridge3 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge10 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17533446527052630801 : Int) * (17533446527052630801 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (307421747117013960399016126255213901601 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P01AtanP1 * (q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (307421747117013960399016126255213901601) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307421747117013960399016126255213901601 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (307421747117013960399016126255213901601 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P01AtanP1 * (q11EdgeS003G026082P01AtanDown ^ 2)) = q11EdgeS003G026082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01AtanDown ^ 2) 1 q11EdgeS003G026082P01AtanP1 q11EdgeS003G026082P01AtanP2 q11EdgeS003G026082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87486e3855815a21 : q11EdgeS003G026082P01AtanP3 = N3.frac (5390162764329260539364232718570456197004902227794595812401) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanP3_exact : (q11EdgeS003G026082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G026082P01AtanP3 = N3.frac (5390162764329260539364232718570456197004902227794595812401) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_87486e3855815a21
  have hBridge2 : q11EdgeS003G026082P01AtanP2 = N3.frac (307421747117013960399016126255213901601) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0035531e275e894c
  have hBridge3 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge10 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (307421747117013960399016126255213901601 : Int) * (17533446527052630801 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (5390162764329260539364232718570456197004902227794595812401 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P01AtanP2 * (q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (5390162764329260539364232718570456197004902227794595812401) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5390162764329260539364232718570456197004902227794595812401 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (5390162764329260539364232718570456197004902227794595812401 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P01AtanP2 * (q11EdgeS003G026082P01AtanDown ^ 2)) = q11EdgeS003G026082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01AtanDown ^ 2) 2 q11EdgeS003G026082P01AtanP2 q11EdgeS003G026082P01AtanP3 q11EdgeS003G026082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_219f6cf7be59359b : q11EdgeS003G026082P01AtanP4 = N3.frac (94508130600477281272200976157363365210910001452483500621486571022404910363201) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanP4_exact : (q11EdgeS003G026082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G026082P01AtanP4 = N3.frac (94508130600477281272200976157363365210910001452483500621486571022404910363201) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_219f6cf7be59359b
  have hBridge2 : q11EdgeS003G026082P01AtanP3 = N3.frac (5390162764329260539364232718570456197004902227794595812401) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_87486e3855815a21
  have hBridge3 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge10 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5390162764329260539364232718570456197004902227794595812401 : Int) * (17533446527052630801 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (94508130600477281272200976157363365210910001452483500621486571022404910363201 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P01AtanP3 * (q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (94508130600477281272200976157363365210910001452483500621486571022404910363201) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94508130600477281272200976157363365210910001452483500621486571022404910363201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (94508130600477281272200976157363365210910001452483500621486571022404910363201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P01AtanP3 * (q11EdgeS003G026082P01AtanDown ^ 2)) = q11EdgeS003G026082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01AtanDown ^ 2) 3 q11EdgeS003G026082P01AtanP3 q11EdgeS003G026082P01AtanP4 q11EdgeS003G026082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a4c4468fece8cac4 : q11EdgeS003G026082P01AtanP5 = N3.frac (1657053254255174850478990077347990737642406523435717516811961430346917050839065441431675469554001) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanP5_exact : (q11EdgeS003G026082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G026082P01AtanP5 = N3.frac (1657053254255174850478990077347990737642406523435717516811961430346917050839065441431675469554001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a4c4468fece8cac4
  have hBridge2 : q11EdgeS003G026082P01AtanP4 = N3.frac (94508130600477281272200976157363365210910001452483500621486571022404910363201) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_219f6cf7be59359b
  have hBridge3 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge10 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94508130600477281272200976157363365210910001452483500621486571022404910363201 : Int) * (17533446527052630801 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1657053254255174850478990077347990737642406523435717516811961430346917050839065441431675469554001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P01AtanP4 * (q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (1657053254255174850478990077347990737642406523435717516811961430346917050839065441431675469554001) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1657053254255174850478990077347990737642406523435717516811961430346917050839065441431675469554001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1657053254255174850478990077347990737642406523435717516811961430346917050839065441431675469554001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P01AtanP4 * (q11EdgeS003G026082P01AtanDown ^ 2)) = q11EdgeS003G026082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01AtanDown ^ 2) 4 q11EdgeS003G026082P01AtanP4 q11EdgeS003G026082P01AtanP5 q11EdgeS003G026082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_302d0804b0203391 : q11EdgeS003G026082P01AtanP6 = N3.frac (29053854625961655493979699368920354050786297534518826109795796337893649666651558352262149905716660739139205185384801) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanP6_exact : (q11EdgeS003G026082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G026082P01AtanP6 = N3.frac (29053854625961655493979699368920354050786297534518826109795796337893649666651558352262149905716660739139205185384801) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_302d0804b0203391
  have hBridge2 : q11EdgeS003G026082P01AtanP5 = N3.frac (1657053254255174850478990077347990737642406523435717516811961430346917050839065441431675469554001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a4c4468fece8cac4
  have hBridge3 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4187295849 : Int) * (-4187295849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (17533446527052630801 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P01AtanDown ^ 2) = (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanDown) := pow_two q11EdgeS003G026082P01AtanDown
  have hBridge10 : (q11EdgeS003G026082P01AtanDown ^ 2) = N3.frac (17533446527052630801) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1657053254255174850478990077347990737642406523435717516811961430346917050839065441431675469554001 : Int) * (17533446527052630801 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (29053854625961655493979699368920354050786297534518826109795796337893649666651558352262149905716660739139205185384801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P01AtanP5 * (q11EdgeS003G026082P01AtanDown ^ 2)) = N3.frac (29053854625961655493979699368920354050786297534518826109795796337893649666651558352262149905716660739139205185384801) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29053854625961655493979699368920354050786297534518826109795796337893649666651558352262149905716660739139205185384801 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (29053854625961655493979699368920354050786297534518826109795796337893649666651558352262149905716660739139205185384801 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P01AtanP5 * (q11EdgeS003G026082P01AtanDown ^ 2)) = q11EdgeS003G026082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P01AtanDown ^ 2) 5 q11EdgeS003G026082P01AtanP5 q11EdgeS003G026082P01AtanP6 q11EdgeS003G026082P01AtanP5_exact hBridge19
def q11EdgeS003G026082P01AtanSeries : QI := ⟨((-21104085737043394224870382568296443213604792023232871553437214751859195256976627604027351570547068276813148517347036273553997396575978102623099 : Rat) / (455 * 2 ^ 468)), ((-21104085736727994531168198786311260782511740209598707843367295950560518471628777398460815971804989941518198438720416203586538325806743642797189 : Rat) / (455 * 2 ^ 468))⟩
def q11EdgeS003G026082P01AtanShifted : QI := ⟨((6089086590032804394250266109898732651831885675604588052710336887606229388054306236611092481230888371384221427986457108660144974530267726133326265371513092981 : Rat) / (43392181396484375 * 2 ^ 468)), ((6089086590062883253045025508965385292725810510457563750308701364650771332339849575827699594012348292788884763421605751532189671496250499807088483882900620427 : Rat) / (43392181396484375 * 2 ^ 468))⟩
def q11EdgeS003G026082P01AtanPositive : QI := ⟨((45858973132397285572839934745271479796422017233306884190081814245229489571315844330708336801037945373124705846887964137568310678204511427190996178885838666613 : Rat) / (43392181396484375 * 2 ^ 468)), ((45858973132427364431800049954115383004915913234454380919245632131830396374315426690238539351865203322086077646360493991605428848835919756344637519267736028299 : Rat) / (43392181396484375 * 2 ^ 468))⟩
def q11EdgeS003G026082P01AtanValue : QI := ⟨((1524665939009 : Rat) / 1099511627776), ((1524665939011 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_869753b5ea9fefbc : q11EdgeS003G026082P01AtanSeries.lo = N3.frac (-21104085737043394224870382568296443213604792023232871553437214751859195256976627604027351570547068276813148517347036273553997396575978102623099) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d615619abbab7dd : q11EdgeS003G026082P01AtanSeries.hi = N3.frac (-21104085736727994531168198786311260782511740209598707843367295950560518471628777398460815971804989941518198438720416203586538325806743642797189) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanSeries_exact : atser q11EdgeS003G026082P01AtanRatio = q11EdgeS003G026082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082P01AtanRatio q11EdgeS003G026082P01AtanDown q11EdgeS003G026082P01AtanUp q11EdgeS003G026082P01AtanH0 q11EdgeS003G026082P01AtanP6 q11EdgeS003G026082P01AtanSeries
    q11EdgeS003G026082P01AtanDown_exact q11EdgeS003G026082P01AtanUp_exact q11EdgeS003G026082P01AtanH0_exact q11EdgeS003G026082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P01AtanDown = N3.frac (-4187295849) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G026082P01AtanUp = N3.frac (-66996733583) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082P01AtanH0 = N3.frac (82097485537135890720032268210146314851546490966711969551692081112518825844237493430825142123361427336546318567) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fbd33a77a7419e90
  have hBridge7 : q11EdgeS003G026082P01AtanP6 = N3.frac (29053854625961655493979699368920354050786297534518826109795796337893649666651558352262149905716660739139205185384801) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_302d0804b0203391
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4187295849 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4187295848 rfl
  have hBridge11 : q11EdgeS003G026082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-4187295849 : Int) * (82097485537135890720032268210146314851546490966711969551692081112518825844237493430825142123361427336546318567 : Int) * (((35 * 2 ^ 396 : Nat) : Int) : Int) = (-343766460402986650560908737822400323860527672855429027282414642168621381391929576813058886257986350613035525731830728383 : Int) * 68719476736 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanH0) = N3.frac (-343766460402986650560908737822400323860527672855429027282414642168621381391929576813058886257986350613035525731830728383) (((35 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G026082P01AtanDown) = N3.frac (4187295849) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4187295849) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4187295849 : Int) * (29053854625961655493979699368920354050786297534518826109795796337893649666651558352262149905716660739139205185384801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (121657084872738687683109239657748118128467798852369614781900756243311480652630304017808580060023114883138865705921052694991049 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G026082P01AtanDown) * q11EdgeS003G026082P01AtanP6) = N3.frac (121657084872738687683109239657748118128467798852369614781900756243311480652630304017808580060023114883138865705921052694991049) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (121657084872738687683109239657748118128467798852369614781900756243311480652630304017808580060023114883138865705921052694991049 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (121657084872738687683109239657748118128467798852369614781900756243311480652630304017808580060023114883138865705921052694991049 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G026082P01AtanDown) * q11EdgeS003G026082P01AtanP6) / (13 : Rat)) = N3.frac (121657084872738687683109239657748118128467798852369614781900756243311480652630304017808580060023114883138865705921052694991049) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-343766460402986650560908737822400323860527672855429027282414642168621381391929576813058886257986350613035525731830728383 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (121657084872738687683109239657748118128467798852369614781900756243311480652630304017808580060023114883138865705921052694991049 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-21104085737043394224870382568296443213604792023232871553437214751859195256976627604027351570547068276813148517347036273553997396575978102623099 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanH0) - (((-q11EdgeS003G026082P01AtanDown) * q11EdgeS003G026082P01AtanP6) / (13 : Rat))) = N3.frac (-21104085737043394224870382568296443213604792023232871553437214751859195256976627604027351570547068276813148517347036273553997396575978102623099) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-343766460402986650560908737822400323860527672855429027282414642168621381391929576813058886257986350613035525731830728383 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (121657084872738687683109239657748118128467798852369614781900756243311480652630304017808580060023114883138865705921052694991049 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-21104085737043385708874441476588305395958015980864602560691295085986160523923690572223705886425787030212544315728994453833397982102289453249669 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanH0) + (((-q11EdgeS003G026082P01AtanDown) * q11EdgeS003G026082P01AtanP6) / (13 : Rat))) = N3.frac (-21104085737043385708874441476588305395958015980864602560691295085986160523923690572223705886425787030212544315728994453833397982102289453249669) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-66996733583 : Int) * 68719476736 - (-4187295849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS003G026082P01AtanUp - q11EdgeS003G026082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-21104085737043385708874441476588305395958015980864602560691295085986160523923690572223705886425787030212544315728994453833397982102289453249669 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 468 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-21104085736727994531168198786311260782511740209598707843367295950560518471628777398460815971804989941518198438720416203586538325806743642797189 : Int) * ((455 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanH0) + (((-q11EdgeS003G026082P01AtanDown) * q11EdgeS003G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P01AtanUp - q11EdgeS003G026082P01AtanDown)) = N3.frac (-21104085736727994531168198786311260782511740209598707843367295950560518471628777398460815971804989941518198438720416203586538325806743642797189) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G026082P01AtanSeries.lo = N3.frac (-21104085737043394224870382568296443213604792023232871553437214751859195256976627604027351570547068276813148517347036273553997396575978102623099) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_869753b5ea9fefbc
  have hBridge53 : q11EdgeS003G026082P01AtanSeries.hi = N3.frac (-21104085736727994531168198786311260782511740209598707843367295950560518471628777398460815971804989941518198438720416203586538325806743642797189) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6d615619abbab7dd
  have hInt54 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-21104085737043394224870382568296443213604792023232871553437214751859195256976627604027351570547068276813148517347036273553997396575978102623099 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (-21104085737043394224870382568296443213604792023232871553437214751859195256976627604027351570547068276813148517347036273553997396575978102623099 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanH0) - (((-q11EdgeS003G026082P01AtanDown) * q11EdgeS003G026082P01AtanP6) / (13 : Rat))) = q11EdgeS003G026082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-21104085736727994531168198786311260782511740209598707843367295950560518471628777398460815971804989941518198438720416203586538325806743642797189 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (-21104085736727994531168198786311260782511740209598707843367295950560518471628777398460815971804989941518198438720416203586538325806743642797189 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G026082P01AtanDown * q11EdgeS003G026082P01AtanH0) + (((-q11EdgeS003G026082P01AtanDown) * q11EdgeS003G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P01AtanUp - q11EdgeS003G026082P01AtanDown)) = q11EdgeS003G026082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d250279919f85f1e : q11EdgeS003G026082P01AtanShifted.lo = N3.frac (6089086590032804394250266109898732651831885675604588052710336887606229388054306236611092481230888371384221427986457108660144974530267726133326265371513092981) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c91728992a463b0b : q11EdgeS003G026082P01AtanShifted.hi = N3.frac (6089086590062883253045025508965385292725810510457563750308701364650771332339849575827699594012348292788884763421605751532189671496250499807088483882900620427) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanShifted_exact : atanS q11EdgeS003G026082P01AtanReduced = q11EdgeS003G026082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082P01AtanReduced q11EdgeS003G026082P01AtanRatio q11EdgeS003G026082P01AtanIndex q11EdgeS003G026082P01AtanSeries q11EdgeS003G026082P01AtanShifted
    q11EdgeS003G026082P01AtanIndex_exact q11EdgeS003G026082P01AtanRatio_exact q11EdgeS003G026082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082P01AtanSeries.lo = N3.frac (-21104085737043394224870382568296443213604792023232871553437214751859195256976627604027351570547068276813148517347036273553997396575978102623099) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_869753b5ea9fefbc
  have hBridge9 : q11EdgeS003G026082P01AtanSeries.hi = N3.frac (-21104085736727994531168198786311260782511740209598707843367295950560518471628777398460815971804989941518198438720416203586538325806743642797189) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6d615619abbab7dd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 468 : Nat) : Int) + (-21104085737043394224870382568296443213604792023232871553437214751859195256976627604027351570547068276813148517347036273553997396575978102623099 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (6089086590032804394250266109898732651831885675604588052710336887606229388054306236611092481230888371384221427986457108660144974530267726133326265371513092981 : Int) * 1000000000000000000000 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G026082P01AtanSeries.lo) = N3.frac (6089086590032804394250266109898732651831885675604588052710336887606229388054306236611092481230888371384221427986457108660144974530267726133326265371513092981) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 468 : Nat) : Int) + (-21104085736727994531168198786311260782511740209598707843367295950560518471628777398460815971804989941518198438720416203586538325806743642797189 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (6089086590062883253045025508965385292725810510457563750308701364650771332339849575827699594012348292788884763421605751532189671496250499807088483882900620427 : Int) * 1000000000000000000000 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G026082P01AtanSeries.hi) = N3.frac (6089086590062883253045025508965385292725810510457563750308701364650771332339849575827699594012348292788884763421605751532189671496250499807088483882900620427) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082P01AtanShifted.lo = N3.frac (6089086590032804394250266109898732651831885675604588052710336887606229388054306236611092481230888371384221427986457108660144974530267726133326265371513092981) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d250279919f85f1e
  have hBridge21 : q11EdgeS003G026082P01AtanShifted.hi = N3.frac (6089086590062883253045025508965385292725810510457563750308701364650771332339849575827699594012348292788884763421605751532189671496250499807088483882900620427) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c91728992a463b0b
  have hInt22 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (6089086590032804394250266109898732651831885675604588052710336887606229388054306236611092481230888371384221427986457108660144974530267726133326265371513092981 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (6089086590032804394250266109898732651831885675604588052710336887606229388054306236611092481230888371384221427986457108660144974530267726133326265371513092981 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G026082P01AtanSeries.lo) = q11EdgeS003G026082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (6089086590062883253045025508965385292725810510457563750308701364650771332339849575827699594012348292788884763421605751532189671496250499807088483882900620427 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (6089086590062883253045025508965385292725810510457563750308701364650771332339849575827699594012348292788884763421605751532189671496250499807088483882900620427 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G026082P01AtanSeries.hi) = q11EdgeS003G026082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_34e10bafefbb1f6c : q11EdgeS003G026082P01AtanPositive.lo = N3.frac (45858973132397285572839934745271479796422017233306884190081814245229489571315844330708336801037945373124705846887964137568310678204511427190996178885838666613) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ca1b66f6fa9f927 : q11EdgeS003G026082P01AtanPositive.hi = N3.frac (45858973132427364431800049954115383004915913234454380919245632131830396374315426690238539351865203322086077646360493991605428848835919756344637519267736028299) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P01AtanPositive_exact : atanP q11EdgeS003G026082P01AtanMagnitude = q11EdgeS003G026082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082P01AtanMagnitude q11EdgeS003G026082P01AtanReduced q11EdgeS003G026082P01AtanShifted q11EdgeS003G026082P01AtanPositive
    q11EdgeS003G026082P01AtanReduced_exact q11EdgeS003G026082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P01AtanMagnitude = N3.frac (315197742461628380567) (58699253693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58699253693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58699253693749999999 rfl
  have hInt7 : (1 : Int) * 58699253693750000000 < (315197742461628380567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256498488767878380566 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082P01AtanShifted.lo = N3.frac (6089086590032804394250266109898732651831885675604588052710336887606229388054306236611092481230888371384221427986457108660144974530267726133326265371513092981) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d250279919f85f1e
  have hBridge24 : q11EdgeS003G026082P01AtanShifted.hi = N3.frac (6089086590062883253045025508965385292725810510457563750308701364650771332339849575827699594012348292788884763421605751532189671496250499807088483882900620427) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c91728992a463b0b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) - (6089086590062883253045025508965385292725810510457563750308701364650771332339849575827699594012348292788884763421605751532189671496250499807088483882900620427 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (45858973132397285572839934745271479796422017233306884190081814245229489571315844330708336801037945373124705846887964137568310678204511427190996178885838666613 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P01AtanShifted.hi) = N3.frac (45858973132397285572839934745271479796422017233306884190081814245229489571315844330708336801037945373124705846887964137568310678204511427190996178885838666613) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) - (6089086590032804394250266109898732651831885675604588052710336887606229388054306236611092481230888371384221427986457108660144974530267726133326265371513092981 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (45858973132427364431800049954115383004915913234454380919245632131830396374315426690238539351865203322086077646360493991605428848835919756344637519267736028299 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P01AtanShifted.lo) = N3.frac (45858973132427364431800049954115383004915913234454380919245632131830396374315426690238539351865203322086077646360493991605428848835919756344637519267736028299) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082P01AtanPositive.lo = N3.frac (45858973132397285572839934745271479796422017233306884190081814245229489571315844330708336801037945373124705846887964137568310678204511427190996178885838666613) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_34e10bafefbb1f6c
  have hBridge46 : q11EdgeS003G026082P01AtanPositive.hi = N3.frac (45858973132427364431800049954115383004915913234454380919245632131830396374315426690238539351865203322086077646360493991605428848835919756344637519267736028299) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ca1b66f6fa9f927
  have hInt47 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (45858973132397285572839934745271479796422017233306884190081814245229489571315844330708336801037945373124705846887964137568310678204511427190996178885838666613 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (45858973132397285572839934745271479796422017233306884190081814245229489571315844330708336801037945373124705846887964137568310678204511427190996178885838666613 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P01AtanShifted.hi) = q11EdgeS003G026082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (45858973132427364431800049954115383004915913234454380919245632131830396374315426690238539351865203322086077646360493991605428848835919756344637519267736028299 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (45858973132427364431800049954115383004915913234454380919245632131830396374315426690238539351865203322086077646360493991605428848835919756344637519267736028299 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P01AtanShifted.lo) = q11EdgeS003G026082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082P01AtanValue_exact : atanI q11EdgeS003G026082P01AtanArgument = q11EdgeS003G026082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082P01AtanArgument q11EdgeS003G026082P01AtanMagnitude q11EdgeS003G026082P01AtanPositive q11EdgeS003G026082P01AtanValue
    q11EdgeS003G026082P01AtanMagnitude_exact q11EdgeS003G026082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P01AtanArgument = N3.frac (315197742461628380567) (58699253693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58699253693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58699253693749999999 rfl
  have hInt7 : (0 : Int) * 58699253693750000000 ≤ (315197742461628380567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315197742461628380567 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P01AtanPositive.lo = N3.frac (45858973132397285572839934745271479796422017233306884190081814245229489571315844330708336801037945373124705846887964137568310678204511427190996178885838666613) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_34e10bafefbb1f6c
  have hBridge10 : q11EdgeS003G026082P01AtanPositive.hi = N3.frac (45858973132427364431800049954115383004915913234454380919245632131830396374315426690238539351865203322086077646360493991605428848835919756344637519267736028299) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ca1b66f6fa9f927
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1524665939009 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) ≤ (45858973132397285572839934745271479796422017233306884190081814245229489571315844330708336801037945373124705846887964137568310678204511427190996178885838666613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12925066099503318918904741263998883619639914413591151888658081828033711975150995440489643888820483038272544137379877684079898917857142265764554402581014642688 rfl
  have hInt13 : (45858973132397285572839934745271479796422017233306884190081814245229489571315844330708336801037945373124705846887964137568310678204511427190996178885838666613 : Int) * 1099511627776 < ((1524665939009 : Int)+1) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20146095855946794601089491994905322693450767497681819854149722234685375634008610070852048918655759194742150595705233411895925456244824582235445597418985357311 rfl
  have hBridge14 : (rdn q11EdgeS003G026082P01AtanPositive.lo) = N3.frac (1524665939009) 1099511627776 := root129_rdn_cert (1524665939009 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1524665939011 : Int)-1) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) < (45858973132427364431800049954115383004915913234454380919245632131830396374315426690238539351865203322086077646360493991605428848835919756344637519267736028299 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12925959320934201335364715869607378888290525052863396005237496409057583941219263224213713934497276589241407413402251503111164242799761978751004033314690433023 rfl
  have hInt17 : (45858973132427364431800049954115383004915913234454380919245632131830396374315426690238539351865203322086077646360493991605428848835919756344637519267736028299 : Int) * 1099511627776 ≤ (1524665939011 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20145202634515912184629517389296827424800156858409575737570307653661503667940342287127978872978965643773287319682859592864660131302204869248995966685309566976 rfl
  have hBridge18 : (rup q11EdgeS003G026082P01AtanPositive.hi) = N3.frac (1524665939011) 1099511627776 := root129_rup_cert (1524665939011 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082P01AtanValue.lo = N3.frac (1524665939009) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G026082P01AtanValue.hi = N3.frac (1524665939011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1524665939009 : Int) * 1099511627776 = (1524665939009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082P01AtanPositive.lo) = q11EdgeS003G026082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1524665939011 : Int) * 1099511627776 = (1524665939011 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082P01AtanPositive.hi) = q11EdgeS003G026082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082P01 : EV := ⟨⟨((-106971169527 : Rat) / 1099511627776), ((-106971169523 : Rat) / 1099511627776)⟩, ⟨((761118277031 : Rat) / 1099511627776), ((95139784629 : Rat) / 137438953472)⟩, ⟨((1524665939009 : Rat) / 1099511627776), ((1524665939011 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G026082P01AtU_exact : edge q11EdgeS003G026082P01U q11EdgeS003G026082Y = q11EdgeS003G026082P01 := by
  refine q11Edge082_exact q11EdgeS003G026082P01U q11EdgeS003G026082Y q11EdgeS003G026082P01LogArgument q11EdgeS003G026082P01AtanArgument q11EdgeS003G026082P01LogValue q11EdgeS003G026082P01AtanValue q11EdgeS003G026082P01
    q11EdgeS003G026082P01LogArgument_exact q11EdgeS003G026082P01AtanArgument_exact q11EdgeS003G026082P01LogValue_exact q11EdgeS003G026082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P01U = N3.frac (315197742461628380567) (160455079090578102500) := rfl
  have hBridge5 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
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
  have hInt17 : 0 < (160455079090578102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160455079090578102499 rfl
  have hInt18 : (0 : Int) * 160455079090578102500 ≤ (315197742461628380567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315197742461628380567 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082P01LogValue.lo = N3.frac (761118277031) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G026082P01LogValue.hi = N3.frac (95139784629) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (761118277031 : Int) * (1099511627776 : Int) = (761118277031 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.lo) = N3.frac (761118277031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (95139784629 : Int) * (137438953472 : Int) = (95139784629 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.hi) = N3.frac (95139784629) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082P01AtanValue.lo = N3.frac (1524665939009) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G026082P01AtanValue.hi = N3.frac (1524665939011) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((761118277031 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-338393350745 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.lo) - (1 : Rat)) = N3.frac (-338393350745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (35284445039161670244927275008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (315197742461628380567 : Int) * (-338393350745 : Int) * (35284445039161670244927275008000 : Int) = (-21332164043769998457811034594483 : Int) * 160455079090578102500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.lo) - (1 : Rat))) = N3.frac (-21332164043769998457811034594483) (35284445039161670244927275008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (1524665939009 : Int) * (2205277814947604390307954688 : Int) = (1118709409401360693306171875 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082P01AtanValue.lo) = N3.frac (1118709409401360693306171875) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (35284445039161670244927275008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (35284445039161670244927275008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-21332164043769998457811034594483 : Int) * 2205277814947604390307954688 + (1118709409401360693306171875 : Int) * 35284445039161670244927275008000) * (35284445039161670244927275008000 : Int) = (-3432813493348227364912284594483 : Int) * 35284445039161670244927275008000 * 2205277814947604390307954688 := rfl
  have hBridge57 : ((q11EdgeS003G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P01AtanValue.lo)) = N3.frac (-3432813493348227364912284594483) (35284445039161670244927275008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((95139784629 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-42299168843 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.hi) - (1 : Rat)) = N3.frac (-42299168843) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22052778149476043903079546880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (315197742461628380567 : Int) * (-42299168843 : Int) * (22052778149476043903079546880000 : Int) = (-13332602527316849318324193073981 : Int) * 160455079090578102500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.hi) - (1 : Rat))) = N3.frac (-13332602527316849318324193073981) (22052778149476043903079546880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (1524665939011 : Int) * (2205277814947604390307954688 : Int) = (1118709409402828174648515625 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082P01AtanValue.hi) = N3.frac (1118709409402828174648515625) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22052778149476043903079546880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22052778149476043903079546880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13332602527316849318324193073981 : Int) * 2205277814947604390307954688 + (1118709409402828174648515625 : Int) * 22052778149476043903079546880000) * (22052778149476043903079546880000 : Int) = (-2145508433288567571839036823981 : Int) * 22052778149476043903079546880000 * 2205277814947604390307954688 := rfl
  have hBridge77 : ((q11EdgeS003G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P01AtanValue.hi)) = N3.frac (-2145508433288567571839036823981) (22052778149476043903079546880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (35284445039161670244927275008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-106971169527 : Int) * 35284445039161670244927275008000 ≤ (-3432813493348227364912284594483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27550763331733964727946882056192 rfl
  have hInt80 : (-3432813493348227364912284594483 : Int) * 1099511627776 < ((-106971169527 : Int)+1) * 35284445039161670244927275008000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7733681707427705516980392951807 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P01AtanValue.lo))) = N3.frac (-106971169527) 1099511627776 := root129_rdn_cert (-106971169527 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22052778149476043903079546880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-106971169523 : Int)-1) * 22052778149476043903079546880000 < (-2145508433288567571839036823981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10516468489081638762230782623743 rfl
  have hInt84 : (-2145508433288567571839036823981 : Int) * 1099511627776 ≤ (-106971169523 : Int) * 22052778149476043903079546880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11536309660394405140848764256256 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P01AtanValue.hi))) = N3.frac (-106971169523) 1099511627776 := root129_rup_cert (-106971169523 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082P01.g.lo = N3.frac (-106971169527) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-106971169527 : Int) * 1099511627776 = (-106971169527 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P01AtanValue.lo))) = q11EdgeS003G026082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082P01.g.hi = N3.frac (-106971169523) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-106971169523 : Int) * 1099511627776 = (-106971169523 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P01AtanValue.hi))) = q11EdgeS003G026082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082P01.l.lo = N3.frac (761118277031) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (761118277031 : Int) * 1099511627776 = (761118277031 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.lo) = q11EdgeS003G026082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082P01.l.hi = N3.frac (95139784629) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (95139784629 : Int) * 137438953472 = (95139784629 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P01LogValue.hi) = q11EdgeS003G026082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082P01.a.lo = N3.frac (1524665939009) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1524665939009 : Int) * 1099511627776 = (1524665939009 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G026082P01AtanValue.lo = q11EdgeS003G026082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082P01.a.hi = N3.frac (1524665939011) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1524665939011 : Int) * 1099511627776 = (1524665939011 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G026082P01AtanValue.hi = q11EdgeS003G026082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082P01_exact : edge (q11EdgeS003G026082X - pinnedEdge 1) q11EdgeS003G026082Y = q11EdgeS003G026082P01 := by
  rw [q11EdgeS003G026082P01U_exact]
  exact q11EdgeS003G026082P01AtU_exact

end Li2Lean.P0.Q11Data
end
