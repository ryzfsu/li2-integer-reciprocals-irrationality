/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G026.Coordinates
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
def q11EdgeS002G026082P01U : Rat := ((5069700081538941750527 : Rat) / 2516755366452890802500)
def q11EdgeS002G026082P01LogArgument : Rat := ((25921525959794964277368110595835107104777729 : Rat) / 6334057574569424671012952508989094006250000)
def q11EdgeS002G026082P01AtanArgument : Rat := ((5069700081538941750527 : Rat) / 468686508275000000000)
theorem q11EdgeS002G026082P01U_exact : q11EdgeS002G026082X - pinnedEdge 1 = q11EdgeS002G026082P01U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 32 - (12 : Int) * 5033510732905781605000) * (2516755366452890802500 : Int) = (5069700081538941750527 : Int) * 5033510732905781605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G026082X - pinnedEdge 1) = N3.frac (5069700081538941750527) (2516755366452890802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082P01U = N3.frac (5069700081538941750527) (2516755366452890802500) := rfl
  have hInt9 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5069700081538941750527 : Int) * 2516755366452890802500 = (5069700081538941750527 : Int) * 2516755366452890802500 := rfl
  have hBridge12 : (q11EdgeS002G026082X - pinnedEdge 1) = q11EdgeS002G026082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082P01LogArgument_exact : q11EdgeS002G026082P01U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082P01LogArgument := by
  have hBridge1 : q11EdgeS002G026082P01U = N3.frac (5069700081538941750527) (2516755366452890802500) := rfl
  have hInt2 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5069700081538941750527 : Int) * (5069700081538941750527 : Int) * (6334057574569424671012952508989094006250000 : Int) = (25701858916755952633892485595835107104777729 : Int) * 2516755366452890802500 * 2516755366452890802500 := rfl
  have hBridge6 : (q11EdgeS002G026082P01U * q11EdgeS002G026082P01U) = N3.frac (25701858916755952633892485595835107104777729) (6334057574569424671012952508989094006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01U ^ 2) = (q11EdgeS002G026082P01U * q11EdgeS002G026082P01U) := pow_two q11EdgeS002G026082P01U
  have hBridge8 : (q11EdgeS002G026082P01U ^ 2) = N3.frac (25701858916755952633892485595835107104777729) (6334057574569424671012952508989094006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt10 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187474603310000000 : Int) * (187474603310000000 : Int) * (1013449211931107947362072401438255041 : Int) = (35146726886241862956100000000000000 : Int) * 1006702146581156321 * 1006702146581156321 := rfl
  have hBridge14 : (q11EdgeS002G026082Y * q11EdgeS002G026082Y) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G026082Y ^ 2) = (q11EdgeS002G026082Y * q11EdgeS002G026082Y) := pow_two q11EdgeS002G026082Y
  have hBridge16 : (q11EdgeS002G026082Y ^ 2) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := hBridge15.trans hBridge14
  have hInt17 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25701858916755952633892485595835107104777729 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 6334057574569424671012952508989094006250000) * (6334057574569424671012952508989094006250000 : Int) = (25921525959794964277368110595835107104777729 : Int) * 6334057574569424671012952508989094006250000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082P01U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (25921525959794964277368110595835107104777729) (6334057574569424671012952508989094006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082P01LogArgument = N3.frac (25921525959794964277368110595835107104777729) (6334057574569424671012952508989094006250000) := rfl
  have hInt23 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25921525959794964277368110595835107104777729 : Int) * 6334057574569424671012952508989094006250000 = (25921525959794964277368110595835107104777729 : Int) * 6334057574569424671012952508989094006250000 := rfl
  have hBridge26 : ((q11EdgeS002G026082P01U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082P01AtanArgument_exact : q11EdgeS002G026082P01U / q11EdgeS002G026082Y = q11EdgeS002G026082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G026082P01U = N3.frac (5069700081538941750527) (2516755366452890802500) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5069700081538941750527 : Int) * 1006702146581156321 * (468686508275000000000 : Int) = (5069700081538941750527 : Int) * 2516755366452890802500 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082P01U / q11EdgeS002G026082Y) = N3.frac (5069700081538941750527) (468686508275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082P01AtanArgument = N3.frac (5069700081538941750527) (468686508275000000000) := rfl
  have hInt10 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5069700081538941750527 : Int) * 468686508275000000000 = (5069700081538941750527 : Int) * 468686508275000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082P01U / q11EdgeS002G026082Y) = q11EdgeS002G026082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082P01LogK : Int := 2
def q11EdgeS002G026082P01LogDown : Rat := ((140613949209 : Rat) / 137438953472)
def q11EdgeS002G026082P01LogUp : Rat := ((1124911593673 : Rat) / 1099511627776)
def q11EdgeS002G026082P01LogY : Rat := ((3174995737 : Rat) / 278052902681)
theorem q11EdgeS002G026082P01LogK_exact : logRed q11EdgeS002G026082P01LogArgument = q11EdgeS002G026082P01LogK := by
  have hBridge1 : q11EdgeS002G026082P01LogArgument = N3.frac (25921525959794964277368110595835107104777729) (6334057574569424671012952508989094006250000) := rfl
  have hInt2 : (6334057574569424671012952508989094006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2581966923127328004996149738535804246892369 : Int) * 25921525959794964277368110595835107104777729 + (-10566453152223930622432446288811871445238837 : Int) * 6334057574569424671012952508989094006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082P01LogArgument.num = (25921525959794964277368110595835107104777729 : Int) ∧ q11EdgeS002G026082P01LogArgument.den = (6334057574569424671012952508989094006250000 : Nat) := N3.canonical hInt2 (2581966923127328004996149738535804246892369) (-10566453152223930622432446288811871445238837) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25921525959794964277368110595835107104777729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25921525959794964277368110595835107104777729 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25921525959794964277368110595835107104777729 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6334057574569424671012952508989094006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6334057574569424671012952508989094006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6334057574569424671012952508989094006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25921525959794964277368110595835107104777729 : Int) * 1 * (25336230298277698684051810035956376025000000 : Int) = (25921525959794964277368110595835107104777729 : Int) * 6334057574569424671012952508989094006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082P01LogArgument / pow2z (2 : Int)) = N3.frac (25921525959794964277368110595835107104777729) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25921525959794964277368110595835107104777729 : Int) * 3 ≤ (4 : Int) * 25336230298277698684051810035956376025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23580343313725901904102908356320182785666813 rfl
  have hBridge42 : (q11EdgeS002G026082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt45 : (2 : Int) * 25336230298277698684051810035956376025000000 ≤ (25921525959794964277368110595835107104777729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27092117282829495464000711715592569264333187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G026082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G026082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25921525959794964277368110595835107104777729 : Int) - (Nat.log2 6334057574569424671012952508989094006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G026082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G026082P01LogDown_exact : rdn (q11EdgeS002G026082P01LogArgument / pow2z q11EdgeS002G026082P01LogK) = q11EdgeS002G026082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G026082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P01LogArgument = N3.frac (25921525959794964277368110595835107104777729) (6334057574569424671012952508989094006250000) := rfl
  have hInt10 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25921525959794964277368110595835107104777729 : Int) * 1 * (25336230298277698684051810035956376025000000 : Int) = (25921525959794964277368110595835107104777729 : Int) * 6334057574569424671012952508989094006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P01LogArgument / pow2z q11EdgeS002G026082P01LogK) = N3.frac (25921525959794964277368110595835107104777729) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25336230298277698684051810035956376025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1124911593672 : Int) * 25336230298277698684051810035956376025000000 ≤ (25921525959794964277368110595835107104777729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15623960323444000616361281909020885662600704 rfl
  have hInt18 : (25921525959794964277368110595835107104777729 : Int) * 1099511627776 < ((1124911593672 : Int)+1) * 25336230298277698684051810035956376025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9712269974833698067690528126935490362399295 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082P01LogArgument / pow2z q11EdgeS002G026082P01LogK)) = N3.frac (1124911593672) 1099511627776 := root129_rdn_cert (1124911593672 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P01LogDown = N3.frac (140613949209) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124911593672 : Int) * 137438953472 = (140613949209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082P01LogArgument / pow2z q11EdgeS002G026082P01LogK)) = q11EdgeS002G026082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P01LogUp_exact : rup (q11EdgeS002G026082P01LogArgument / pow2z q11EdgeS002G026082P01LogK) = q11EdgeS002G026082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G026082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P01LogArgument = N3.frac (25921525959794964277368110595835107104777729) (6334057574569424671012952508989094006250000) := rfl
  have hInt10 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25921525959794964277368110595835107104777729 : Int) * 1 * (25336230298277698684051810035956376025000000 : Int) = (25921525959794964277368110595835107104777729 : Int) * 6334057574569424671012952508989094006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P01LogArgument / pow2z q11EdgeS002G026082P01LogK) = N3.frac (25921525959794964277368110595835107104777729) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25336230298277698684051810035956376025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1124911593673 : Int)-1) * 25336230298277698684051810035956376025000000 < (25921525959794964277368110595835107104777729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15623960323444000616361281909020885662600703 rfl
  have hInt18 : (25921525959794964277368110595835107104777729 : Int) * 1099511627776 ≤ (1124911593673 : Int) * 25336230298277698684051810035956376025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9712269974833698067690528126935490362399296 rfl
  have hBridge19 : (rup (q11EdgeS002G026082P01LogArgument / pow2z q11EdgeS002G026082P01LogK)) = N3.frac (1124911593673) 1099511627776 := root129_rup_cert (1124911593673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P01LogUp = N3.frac (1124911593673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124911593673 : Int) * 1099511627776 = (1124911593673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082P01LogArgument / pow2z q11EdgeS002G026082P01LogK)) = q11EdgeS002G026082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P01LogY_exact : logCoordinate q11EdgeS002G026082P01LogDown = q11EdgeS002G026082P01LogY := by
  have hBridge1 : q11EdgeS002G026082P01LogDown = N3.frac (140613949209) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((140613949209 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (3174995737 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082P01LogDown - (1 : Rat)) = N3.frac (3174995737) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((140613949209 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (278052902681 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082P01LogDown + (1 : Rat)) = N3.frac (278052902681) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3174995737 : Int) * 137438953472 * (278052902681 : Int) = (3174995737 : Int) * 137438953472 * (278052902681 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082P01LogDown - (1 : Rat)) / (q11EdgeS002G026082P01LogDown + (1 : Rat))) = N3.frac (3174995737) (278052902681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082P01LogDown = ((q11EdgeS002G026082P01LogDown - (1 : Rat)) / (q11EdgeS002G026082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082P01LogDown = N3.frac (3174995737) (278052902681) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt23 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3174995737 : Int) * 278052902681 = (3174995737 : Int) * 278052902681 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082P01LogDown = q11EdgeS002G026082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082P01LogH0 : Rat := ((9571862405800185000412648560277758753469464331761286352971990913609842597164464562251078610565767807237843198470712748 : Rat) / 9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465)
def q11EdgeS002G026082P01LogH1 : Rat := ((41270091051076109655339899540011568567150802960052338055220153675266998504263991819799022127907 : Rat) / 123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065)
def q11EdgeS002G026082P01LogH2 : Rat := ((320286241402046965979673245426148516553742410188080981890290446599443808 : Rat) / 1601282059752099062505646054019109107743744989458994791873053874417560665)
def q11EdgeS002G026082P01LogH3 : Rat := ((591819093160630743960990527858544568973322195215 : Rat) / 4142313529323296854415788888769252695679928632853)
def q11EdgeS002G026082P01LogH4 : Rat := ((850538308963995940423892 : Rat) / 7654028252243636041788339)
def q11EdgeS002G026082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P01LogP1 : Rat := ((10080597929968173169 : Rat) / 77313416689329656987761)
def q11EdgeS002G026082P01LogP2 : Rat := ((101618454625678617926606893287171502561 : Rat) / 5977364400177917538839522206016237656103793121)
def q11EdgeS002G026082P01LogP3 : Rat := ((1024374783346180607334361698761328256275320456849974985809 : Rat) / 462130464574920364359493810683725572220417024374890271824835172992081)
def q11EdgeS002G026082P01LogP4 : Rat := ((10326310320511104100590688853719621093980155203660512848846977829142429558721 : Rat) / 35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641)
def q11EdgeS002G026082P01LogP5 : Rat := ((104095382441153218805004547092247178346039769905156752729804573867395487776584863067035182156849 : Rat) / 2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801)
def q11EdgeS002G026082P01LogP6 : Rat := ((1049343696755534458153730960118681523408892835848153190617539526634558769736477060503260376293512294309009751384481 : Rat) / 213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561)
theorem q11EdgeS002G026082P01LogH6_exact : hsum (q11EdgeS002G026082P01LogY ^ 2) 6 0 = q11EdgeS002G026082P01LogH6 := by
  have hBridge1 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt2 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge6 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge8 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082P01LogH5_exact : hsum (q11EdgeS002G026082P01LogY ^ 2) 5 1 = q11EdgeS002G026082P01LogH5 := by
  have hBridge1 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt2 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge6 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge8 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10080597929968173169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77313416689329656987761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH6)) = q11EdgeS002G026082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 5 0 q11EdgeS002G026082P01LogH6 q11EdgeS002G026082P01LogH5 q11EdgeS002G026082P01LogH6_exact hBridge32
theorem q11EdgeS002G026082P01LogH4_exact : hsum (q11EdgeS002G026082P01LogY ^ 2) 4 2 = q11EdgeS002G026082P01LogH4 := by
  have hBridge1 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt2 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge6 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge8 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P01LogH4 = N3.frac (850538308963995940423892) (7654028252243636041788339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (850447583582626226865371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10080597929968173169 : Int) * (1 : Int) * (850447583582626226865371 : Int) = (10080597929968173169 : Int) * 77313416689329656987761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH5) = N3.frac (10080597929968173169) (850447583582626226865371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (850447583582626226865371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7654028252243636041788339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 850447583582626226865371 + (10080597929968173169 : Int) * 9) * (7654028252243636041788339 : Int) = (850538308963995940423892 : Int) * 9 * 850447583582626226865371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH5)) = N3.frac (850538308963995940423892) (7654028252243636041788339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7654028252243636041788339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7654028252243636041788339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (850538308963995940423892 : Int) * 7654028252243636041788339 = (850538308963995940423892 : Int) * 7654028252243636041788339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH5)) = q11EdgeS002G026082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 4 1 q11EdgeS002G026082P01LogH5 q11EdgeS002G026082P01LogH4 q11EdgeS002G026082P01LogH5_exact hBridge32
theorem q11EdgeS002G026082P01LogH3_exact : hsum (q11EdgeS002G026082P01LogY ^ 2) 3 3 = q11EdgeS002G026082P01LogH3 := by
  have hBridge1 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt2 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge6 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge8 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P01LogH3 = N3.frac (591819093160630743960990527858544568973322195215) (4142313529323296854415788888769252695679928632853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P01LogH4 = N3.frac (850538308963995940423892) (7654028252243636041788339) := rfl
  have hInt19 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7654028252243636041788339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (591759075617613836345112698395607527954275518979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10080597929968173169 : Int) * (850538308963995940423892 : Int) * (591759075617613836345112698395607527954275518979 : Int) = (8573934716701087982547066133863002720953748 : Int) * 77313416689329656987761 * 7654028252243636041788339 := rfl
  have hBridge23 : ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH4) = N3.frac (8573934716701087982547066133863002720953748) (591759075617613836345112698395607527954275518979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (591759075617613836345112698395607527954275518979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4142313529323296854415788888769252695679928632853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 591759075617613836345112698395607527954275518979 + (8573934716701087982547066133863002720953748 : Int) * 7) * (4142313529323296854415788888769252695679928632853 : Int) = (591819093160630743960990527858544568973322195215 : Int) * 7 * 591759075617613836345112698395607527954275518979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH4)) = N3.frac (591819093160630743960990527858544568973322195215) (4142313529323296854415788888769252695679928632853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4142313529323296854415788888769252695679928632853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4142313529323296854415788888769252695679928632853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (591819093160630743960990527858544568973322195215 : Int) * 4142313529323296854415788888769252695679928632853 = (591819093160630743960990527858544568973322195215 : Int) * 4142313529323296854415788888769252695679928632853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH4)) = q11EdgeS002G026082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 3 2 q11EdgeS002G026082P01LogH4 q11EdgeS002G026082P01LogH3 q11EdgeS002G026082P01LogH4_exact hBridge32
theorem q11EdgeS002G026082P01LogH2_exact : hsum (q11EdgeS002G026082P01LogY ^ 2) 2 4 = q11EdgeS002G026082P01LogH2 := by
  have hBridge1 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt2 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge6 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge8 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P01LogH2 = N3.frac (320286241402046965979673245426148516553742410188080981890290446599443808) (1601282059752099062505646054019109107743744989458994791873053874417560665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P01LogH3 = N3.frac (591819093160630743960990527858544568973322195215) (4142313529323296854415788888769252695679928632853) := rfl
  have hInt19 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4142313529323296854415788888769252695679928632853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (320256411950419812501129210803821821548748997891798958374610774883512133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10080597929968173169 : Int) * (591819093160630743960990527858544568973322195215 : Int) * (320256411950419812501129210803821821548748997891798958374610774883512133 : Int) = (5965890325430695708806924465339000998682459256404703135934343186335 : Int) * 77313416689329656987761 * 4142313529323296854415788888769252695679928632853 := rfl
  have hBridge23 : ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH3) = N3.frac (5965890325430695708806924465339000998682459256404703135934343186335) (320256411950419812501129210803821821548748997891798958374610774883512133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (320256411950419812501129210803821821548748997891798958374610774883512133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1601282059752099062505646054019109107743744989458994791873053874417560665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 320256411950419812501129210803821821548748997891798958374610774883512133 + (5965890325430695708806924465339000998682459256404703135934343186335 : Int) * 5) * (1601282059752099062505646054019109107743744989458994791873053874417560665 : Int) = (320286241402046965979673245426148516553742410188080981890290446599443808 : Int) * 5 * 320256411950419812501129210803821821548748997891798958374610774883512133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH3)) = N3.frac (320286241402046965979673245426148516553742410188080981890290446599443808) (1601282059752099062505646054019109107743744989458994791873053874417560665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1601282059752099062505646054019109107743744989458994791873053874417560665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1601282059752099062505646054019109107743744989458994791873053874417560665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (320286241402046965979673245426148516553742410188080981890290446599443808 : Int) * 1601282059752099062505646054019109107743744989458994791873053874417560665 = (320286241402046965979673245426148516553742410188080981890290446599443808 : Int) * 1601282059752099062505646054019109107743744989458994791873053874417560665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH3)) = q11EdgeS002G026082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 2 3 q11EdgeS002G026082P01LogH3 q11EdgeS002G026082P01LogH2 q11EdgeS002G026082P01LogH3_exact hBridge32
theorem q11EdgeS002G026082P01LogH1_exact : hsum (q11EdgeS002G026082P01LogY ^ 2) 1 5 = q11EdgeS002G026082P01LogH1 := by
  have hBridge1 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt2 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge6 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge8 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P01LogH1 = N3.frac (41270091051076109655339899540011568567150802960052338055220153675266998504263991819799022127907) (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P01LogH2 = N3.frac (320286241402046965979673245426148516553742410188080981890290446599443808) (1601282059752099062505646054019109107743744989458994791873053874417560665) := rfl
  have hInt19 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1601282059752099062505646054019109107743744989458994791873053874417560665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10080597929968173169 : Int) * (320286241402046965979673245426148516553742410188080981890290446599443808 : Int) * (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 : Int) = (3228676822074761246940746388078916894026826922077923394609040631464192455491282417228787552 : Int) * 77313416689329656987761 * 1601282059752099062505646054019109107743744989458994791873053874417560665 := rfl
  have hBridge23 : ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH2) = N3.frac (3228676822074761246940746388078916894026826922077923394609040631464192455491282417228787552) (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 + (3228676822074761246940746388078916894026826922077923394609040631464192455491282417228787552 : Int) * 3) * (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 : Int) = (41270091051076109655339899540011568567150802960052338055220153675266998504263991819799022127907 : Int) * 3 * 123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH2)) = N3.frac (41270091051076109655339899540011568567150802960052338055220153675266998504263991819799022127907) (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41270091051076109655339899540011568567150802960052338055220153675266998504263991819799022127907 : Int) * 123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 = (41270091051076109655339899540011568567150802960052338055220153675266998504263991819799022127907 : Int) * 123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH2)) = q11EdgeS002G026082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 1 4 q11EdgeS002G026082P01LogH2 q11EdgeS002G026082P01LogH1 q11EdgeS002G026082P01LogH2_exact hBridge32
theorem q11EdgeS002G026082P01LogH0_exact : hsum (q11EdgeS002G026082P01LogY ^ 2) 0 6 = q11EdgeS002G026082P01LogH0 := by
  have hBridge1 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt2 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge6 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge8 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P01LogH0 = N3.frac (9571862405800185000412648560277758753469464331761286352971990913609842597164464562251078610565767807237843198470712748) (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P01LogH1 = N3.frac (41270091051076109655339899540011568567150802960052338055220153675266998504263991819799022127907) (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065) := rfl
  have hInt19 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10080597929968173169 : Int) * (41270091051076109655339899540011568567150802960052338055220153675266998504263991819799022127907 : Int) * (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 : Int) = (416027194419075859050835193039310599043856524386109850933788621318740036820579940470930492631569373501279843527283 : Int) * 77313416689329656987761 * 123800587122762104682278876380870468950770328399390780395476633903906602935425501612145380021065 := rfl
  have hBridge23 : ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH1) = N3.frac (416027194419075859050835193039310599043856524386109850933788621318740036820579940470930492631569373501279843527283) (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 + (416027194419075859050835193039310599043856524386109850933788621318740036820579940470930492631569373501279843527283 : Int) * 1) * (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 : Int) = (9571862405800185000412648560277758753469464331761286352971990913609842597164464562251078610565767807237843198470712748 : Int) * 1 * 9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH1)) = N3.frac (9571862405800185000412648560277758753469464331761286352971990913609842597164464562251078610565767807237843198470712748) (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9571862405800185000412648560277758753469464331761286352971990913609842597164464562251078610565767807237843198470712748 : Int) * 9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 = (9571862405800185000412648560277758753469464331761286352971990913609842597164464562251078610565767807237843198470712748 : Int) * 9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P01LogY ^ 2) * q11EdgeS002G026082P01LogH1)) = q11EdgeS002G026082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 0 5 q11EdgeS002G026082P01LogH1 q11EdgeS002G026082P01LogH0 q11EdgeS002G026082P01LogH1_exact hBridge32
theorem q11EdgeS002G026082P01LogP0_exact : (q11EdgeS002G026082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P01LogP0 := by
  have hBridge1 : q11EdgeS002G026082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082P01LogP1_exact : (q11EdgeS002G026082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P01LogP1 := by
  have hBridge1 : q11EdgeS002G026082P01LogP1 = N3.frac (10080597929968173169) (77313416689329656987761) := rfl
  have hBridge2 : q11EdgeS002G026082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt4 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge8 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge10 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10080597929968173169 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 1 * 77313416689329656987761 := rfl
  have hBridge15 : (q11EdgeS002G026082P01LogP0 * (q11EdgeS002G026082P01LogY ^ 2)) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10080597929968173169 : Int) * 77313416689329656987761 = (10080597929968173169 : Int) * 77313416689329656987761 := rfl
  have hBridge19 : (q11EdgeS002G026082P01LogP0 * (q11EdgeS002G026082P01LogY ^ 2)) = q11EdgeS002G026082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 0 q11EdgeS002G026082P01LogP0 q11EdgeS002G026082P01LogP1 q11EdgeS002G026082P01LogP0_exact hBridge19
theorem q11EdgeS002G026082P01LogP2_exact : (q11EdgeS002G026082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P01LogP2 := by
  have hBridge1 : q11EdgeS002G026082P01LogP2 = N3.frac (101618454625678617926606893287171502561) (5977364400177917538839522206016237656103793121) := rfl
  have hBridge2 : q11EdgeS002G026082P01LogP1 = N3.frac (10080597929968173169) (77313416689329656987761) := rfl
  have hBridge3 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt4 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge8 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge10 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge9.trans hBridge8
  have hInt11 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5977364400177917538839522206016237656103793121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10080597929968173169 : Int) * (10080597929968173169 : Int) * (5977364400177917538839522206016237656103793121 : Int) = (101618454625678617926606893287171502561 : Int) * 77313416689329656987761 * 77313416689329656987761 := rfl
  have hBridge15 : (q11EdgeS002G026082P01LogP1 * (q11EdgeS002G026082P01LogY ^ 2)) = N3.frac (101618454625678617926606893287171502561) (5977364400177917538839522206016237656103793121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5977364400177917538839522206016237656103793121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5977364400177917538839522206016237656103793121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101618454625678617926606893287171502561 : Int) * 5977364400177917538839522206016237656103793121 = (101618454625678617926606893287171502561 : Int) * 5977364400177917538839522206016237656103793121 := rfl
  have hBridge19 : (q11EdgeS002G026082P01LogP1 * (q11EdgeS002G026082P01LogY ^ 2)) = q11EdgeS002G026082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 1 q11EdgeS002G026082P01LogP1 q11EdgeS002G026082P01LogP2 q11EdgeS002G026082P01LogP1_exact hBridge19
theorem q11EdgeS002G026082P01LogP3_exact : (q11EdgeS002G026082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P01LogP3 := by
  have hBridge1 : q11EdgeS002G026082P01LogP3 = N3.frac (1024374783346180607334361698761328256275320456849974985809) (462130464574920364359493810683725572220417024374890271824835172992081) := rfl
  have hBridge2 : q11EdgeS002G026082P01LogP2 = N3.frac (101618454625678617926606893287171502561) (5977364400177917538839522206016237656103793121) := rfl
  have hBridge3 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt4 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge8 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge10 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge9.trans hBridge8
  have hInt11 : (5977364400177917538839522206016237656103793121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (462130464574920364359493810683725572220417024374890271824835172992081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101618454625678617926606893287171502561 : Int) * (10080597929968173169 : Int) * (462130464574920364359493810683725572220417024374890271824835172992081 : Int) = (1024374783346180607334361698761328256275320456849974985809 : Int) * 5977364400177917538839522206016237656103793121 * 77313416689329656987761 := rfl
  have hBridge15 : (q11EdgeS002G026082P01LogP2 * (q11EdgeS002G026082P01LogY ^ 2)) = N3.frac (1024374783346180607334361698761328256275320456849974985809) (462130464574920364359493810683725572220417024374890271824835172992081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (462130464574920364359493810683725572220417024374890271824835172992081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (462130464574920364359493810683725572220417024374890271824835172992081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1024374783346180607334361698761328256275320456849974985809 : Int) * 462130464574920364359493810683725572220417024374890271824835172992081 = (1024374783346180607334361698761328256275320456849974985809 : Int) * 462130464574920364359493810683725572220417024374890271824835172992081 := rfl
  have hBridge19 : (q11EdgeS002G026082P01LogP2 * (q11EdgeS002G026082P01LogY ^ 2)) = q11EdgeS002G026082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 2 q11EdgeS002G026082P01LogP2 q11EdgeS002G026082P01LogP3 q11EdgeS002G026082P01LogP2_exact hBridge19
theorem q11EdgeS002G026082P01LogP4_exact : (q11EdgeS002G026082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P01LogP4 := by
  have hBridge1 : q11EdgeS002G026082P01LogP4 = N3.frac (10326310320511104100590688853719621093980155203660512848846977829142429558721) (35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641) := rfl
  have hBridge2 : q11EdgeS002G026082P01LogP3 = N3.frac (1024374783346180607334361698761328256275320456849974985809) (462130464574920364359493810683725572220417024374890271824835172992081) := rfl
  have hBridge3 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt4 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge8 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge10 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge9.trans hBridge8
  have hInt11 : (462130464574920364359493810683725572220417024374890271824835172992081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1024374783346180607334361698761328256275320456849974985809 : Int) * (10080597929968173169 : Int) * (35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641 : Int) = (10326310320511104100590688853719621093980155203660512848846977829142429558721 : Int) * 462130464574920364359493810683725572220417024374890271824835172992081 * 77313416689329656987761 := rfl
  have hBridge15 : (q11EdgeS002G026082P01LogP3 * (q11EdgeS002G026082P01LogY ^ 2)) = N3.frac (10326310320511104100590688853719621093980155203660512848846977829142429558721) (35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10326310320511104100590688853719621093980155203660512848846977829142429558721 : Int) * 35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641 = (10326310320511104100590688853719621093980155203660512848846977829142429558721 : Int) * 35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641 := rfl
  have hBridge19 : (q11EdgeS002G026082P01LogP3 * (q11EdgeS002G026082P01LogY ^ 2)) = q11EdgeS002G026082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 3 q11EdgeS002G026082P01LogP3 q11EdgeS002G026082P01LogP4 q11EdgeS002G026082P01LogP3_exact hBridge19
theorem q11EdgeS002G026082P01LogP5_exact : (q11EdgeS002G026082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P01LogP5 := by
  have hBridge1 : q11EdgeS002G026082P01LogP5 = N3.frac (104095382441153218805004547092247178346039769905156752729804573867395487776584863067035182156849) (2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801) := rfl
  have hBridge2 : q11EdgeS002G026082P01LogP4 = N3.frac (10326310320511104100590688853719621093980155203660512848846977829142429558721) (35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641) := rfl
  have hBridge3 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt4 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge8 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge10 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge9.trans hBridge8
  have hInt11 : (35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10326310320511104100590688853719621093980155203660512848846977829142429558721 : Int) * (10080597929968173169 : Int) * (2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801 : Int) = (104095382441153218805004547092247178346039769905156752729804573867395487776584863067035182156849 : Int) * 35728885172514315925621609345128562467754784530848710070844627389294834901998701763966920641 * 77313416689329656987761 := rfl
  have hBridge15 : (q11EdgeS002G026082P01LogP4 * (q11EdgeS002G026082P01LogY ^ 2)) = N3.frac (104095382441153218805004547092247178346039769905156752729804573867395487776584863067035182156849) (2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104095382441153218805004547092247178346039769905156752729804573867395487776584863067035182156849 : Int) * 2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801 = (104095382441153218805004547092247178346039769905156752729804573867395487776584863067035182156849 : Int) * 2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801 := rfl
  have hBridge19 : (q11EdgeS002G026082P01LogP4 * (q11EdgeS002G026082P01LogY ^ 2)) = q11EdgeS002G026082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 4 q11EdgeS002G026082P01LogP4 q11EdgeS002G026082P01LogP5 q11EdgeS002G026082P01LogP4_exact hBridge19
theorem q11EdgeS002G026082P01LogP6_exact : (q11EdgeS002G026082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P01LogP6 := by
  have hBridge1 : q11EdgeS002G026082P01LogP6 = N3.frac (1049343696755534458153730960118681523408892835848153190617539526634558769736477060503260376293512294309009751384481) (213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561) := rfl
  have hBridge2 : q11EdgeS002G026082P01LogP5 = N3.frac (104095382441153218805004547092247178346039769905156752729804573867395487776584863067035182156849) (2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801) := rfl
  have hBridge3 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hInt4 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge8 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge10 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge9.trans hBridge8
  have hInt11 : (2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104095382441153218805004547092247178346039769905156752729804573867395487776584863067035182156849 : Int) * (10080597929968173169 : Int) * (213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561 : Int) = (1049343696755534458153730960118681523408892835848153190617539526634558769736477060503260376293512294309009751384481 : Int) * 2762322187187811233637401940861390892603295952449321859486596572868260853427891481186322562791669909917558995274801 * 77313416689329656987761 := rfl
  have hBridge15 : (q11EdgeS002G026082P01LogP5 * (q11EdgeS002G026082P01LogY ^ 2)) = N3.frac (1049343696755534458153730960118681523408892835848153190617539526634558769736477060503260376293512294309009751384481) (213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1049343696755534458153730960118681523408892835848153190617539526634558769736477060503260376293512294309009751384481 : Int) * 213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561 = (1049343696755534458153730960118681523408892835848153190617539526634558769736477060503260376293512294309009751384481 : Int) * 213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561 := rfl
  have hBridge19 : (q11EdgeS002G026082P01LogP5 * (q11EdgeS002G026082P01LogY ^ 2)) = q11EdgeS002G026082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01LogY ^ 2) 5 q11EdgeS002G026082P01LogP5 q11EdgeS002G026082P01LogP6 q11EdgeS002G026082P01LogP5_exact hBridge19
def q11EdgeS002G026082P01LogPositive : QI := ⟨((1549357792925 : Rat) / 1099511627776), ((1549357792927 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082P01LogPositive_exact : logPos q11EdgeS002G026082P01LogArgument q11EdgeS002G026082P01LogK = q11EdgeS002G026082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082P01LogArgument q11EdgeS002G026082P01LogK q11EdgeS002G026082P01LogDown q11EdgeS002G026082P01LogUp q11EdgeS002G026082P01LogY q11EdgeS002G026082P01LogH0 q11EdgeS002G026082P01LogP6 q11EdgeS002G026082P01LogPositive
    q11EdgeS002G026082P01LogDown_exact q11EdgeS002G026082P01LogUp_exact q11EdgeS002G026082P01LogY_exact q11EdgeS002G026082P01LogH0_exact q11EdgeS002G026082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P01LogDown = N3.frac (140613949209) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G026082P01LogUp = N3.frac (1124911593673) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082P01LogY = N3.frac (3174995737) (278052902681) := rfl
  have hBridge7 : q11EdgeS002G026082P01LogH0 = N3.frac (9571862405800185000412648560277758753469464331761286352971990913609842597164464562251078610565767807237843198470712748) (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465) := rfl
  have hBridge8 : q11EdgeS002G026082P01LogP6 = N3.frac (1049343696755534458153730960118681523408892835848153190617539526634558769736477060503260376293512294309009751384481) (213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (140613949209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140613949208 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (278052902681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278052902680 rfl
  have hInt15 : (0 : Int) * 278052902681 ≤ (3174995737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3174995737 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G026082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3174995737 : Int) * (9571862405800185000412648560277758753469464331761286352971990913609842597164464562251078610565767807237843198470712748 : Int) * (2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665 : Int) = (30390622333566151450121502419761071578179983213015637872322348431113985527238183273034745712198195946111989900218957894251555276 : Int) * 278052902681 * 9571446378605765924553597725084719442870420475236900243121057124988523857127643982310607680073136237864341918627185465 := rfl
  have hBridge21 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogH0) = N3.frac (30390622333566151450121502419761071578179983213015637872322348431113985527238183273034745712198195946111989900218957894251555276) (2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (30390622333566151450121502419761071578179983213015637872322348431113985527238183273034745712198195946111989900218957894251555276 : Int) * (2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665 : Int) = (60781244667132302900243004839522143156359966426031275744644696862227971054476366546069491424396391892223979800437915788503110552 : Int) * 1 * 2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogH0)) = N3.frac (60781244667132302900243004839522143156359966426031275744644696862227971054476366546069491424396391892223979800437915788503110552) (2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (59382247566251669454876479964369944245818370178424195504384305070078664428686417845838636543125530360787101111713037833987320172729129358914509914041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3174995737 : Int) * (1049343696755534458153730960118681523408892835848153190617539526634558769736477060503260376293512294309009751384481 : Int) * (59382247566251669454876479964369944245818370178424195504384305070078664428686417845838636543125530360787101111713037833987320172729129358914509914041 : Int) = (3331661763846642635794700689021730850883900461707727159533636394493722050789279280496142769332917395188195321337157022957497 : Int) * 278052902681 * 213564566288231725819537300428049632995078649129781912677188395382808725991982904912455394181584218542442143920907316492778189530088710561 := rfl
  have hBridge31 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) = N3.frac (3331661763846642635794700689021730850883900461707727159533636394493722050789279280496142769332917395188195321337157022957497) (59382247566251669454876479964369944245818370178424195504384305070078664428686417845838636543125530360787101111713037833987320172729129358914509914041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (278052902681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3174995737 : Int) * (3174995737 : Int) * (77313416689329656987761 : Int) = (10080597929968173169 : Int) * 278052902681 * 278052902681 := rfl
  have hBridge36 : (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) = N3.frac (10080597929968173169) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G026082P01LogY ^ 2) = (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogY) := pow_two q11EdgeS002G026082P01LogY
  have hBridge38 : (q11EdgeS002G026082P01LogY ^ 2) = N3.frac (10080597929968173169) (77313416689329656987761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77313416689329656987761 - (10080597929968173169 : Int) * 1) * (77313416689329656987761 : Int) = (77303336091399688814592 : Int) * 1 * 77313416689329656987761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2)) = N3.frac (77303336091399688814592) (77313416689329656987761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (59382247566251669454876479964369944245818370178424195504384305070078664428686417845838636543125530360787101111713037833987320172729129358914509914041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77313416689329656987761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59374504944239520939897036330601197700250461909531068115474450094412547873860529582324672192997924241815416409752254986374300161672633162968441290752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77303336091399688814592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3331661763846642635794700689021730850883900461707727159533636394493722050789279280496142769332917395188195321337157022957497 : Int) * 77313416689329656987761 * (59374504944239520939897036330601197700250461909531068115474450094412547873860529582324672192997924241815416409752254986374300161672633162968441290752 : Int) = (3331661763846642635794700689021730850883900461707727159533636394493722050789279280496142769332917395188195321337157022957497 : Int) * 59382247566251669454876479964369944245818370178424195504384305070078664428686417845838636543125530360787101111713037833987320172729129358914509914041 * (77303336091399688814592 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) / ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2))) = N3.frac (3331661763846642635794700689021730850883900461707727159533636394493722050789279280496142769332917395188195321337157022957497) (59374504944239520939897036330601197700250461909531068115474450094412547873860529582324672192997924241815416409752254986374300161672633162968441290752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59374504944239520939897036330601197700250461909531068115474450094412547873860529582324672192997924241815416409752254986374300161672633162968441290752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (29687252472119760469948518165300598850125230954765534057737225047206273936930264791162336096498962120907708204876127493187150080836316581484220645376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3331661763846642635794700689021730850883900461707727159533636394493722050789279280496142769332917395188195321337157022957497 : Int) * (29687252472119760469948518165300598850125230954765534057737225047206273936930264791162336096498962120907708204876127493187150080836316581484220645376 : Int) = (3331661763846642635794700689021730850883900461707727159533636394493722050789279280496142769332917395188195321337157022957497 : Int) * 1 * 59374504944239520939897036330601197700250461909531068115474450094412547873860529582324672192997924241815416409752254986374300161672633162968441290752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) / ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2)))) = N3.frac (3331661763846642635794700689021730850883900461707727159533636394493722050789279280496142769332917395188195321337157022957497) (29687252472119760469948518165300598850125230954765534057737225047206273936930264791162336096498962120907708204876127493187150080836316581484220645376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G026082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G026082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G026082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G026082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1124911593673 : Int) * 137438953472 - (140613949209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G026082P01LogUp - q11EdgeS002G026082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1124911593672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (140613949209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1124911593672 : Int) = (1 : Int) * 1099511627776 * (140613949209 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G026082P01LogUp - q11EdgeS002G026082P01LogDown) / q11EdgeS002G026082P01LogDown) = N3.frac (1) (1124911593672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (29687252472119760469948518165300598850125230954765534057737225047206273936930264791162336096498962120907708204876127493187150080836316581484220645376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((60781244667132302900243004839522143156359966426031275744644696862227971054476366546069491424396391892223979800437915788503110552 : Int) * 29687252472119760469948518165300598850125230954765534057737225047206273936930264791162336096498962120907708204876127493187150080836316581484220645376 - (3331661763846642635794700689021730850883900461707727159533636394493722050789279280496142769332917395188195321337157022957497 : Int) * 2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665) * (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 : Int) = (783098830759487235981784732005920917542048786020516286642905671490819475986178957452988972721303738321866204192996786394942692981767599162077418553429 : Int) * 2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665 * 29687252472119760469948518165300598850125230954765534057737225047206273936930264791162336096498962120907708204876127493187150080836316581484220645376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) / ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2))))) = N3.frac (783098830759487235981784732005920917542048786020516286642905671490819475986178957452988972721303738321866204192996786394942692981767599162077418553429) (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G026082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((783098830759487235981784732005920917542048786020516286642905671490819475986178957452988972721303738321866204192996786394942692981767599162077418553429 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280) * (3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000 : Int) = (4607909821356218171607682798482098243996487111713964303392416095765293437569228434849413977263810786814424729522946059211782268418109901583843485502444017730174852677 : Int) * 34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) / ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2))))) + ((q11EdgeS002G026082P01LogK : Rat) * L2.lo)) = N3.frac (4607909821356218171607682798482098243996487111713964303392416095765293437569228434849413977263810786814424729522946059211782268418109901583843485502444017730174852677) (3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (29687252472119760469948518165300598850125230954765534057737225047206273936930264791162336096498962120907708204876127493187150080836316581484220645376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((60781244667132302900243004839522143156359966426031275744644696862227971054476366546069491424396391892223979800437915788503110552 : Int) * 29687252472119760469948518165300598850125230954765534057737225047206273936930264791162336096498962120907708204876127493187150080836316581484220645376 + (3331661763846642635794700689021730850883900461707727159533636394493722050789279280496142769332917395188195321337157022957497 : Int) * 2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665) * (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 : Int) = (783098830759487235981792428144595403286537471779107926841171213300886020835917480153060253219241061557004150282793945434125577712959887994800450371499 : Int) * 2661368448426878913085367496621404487728637563694595593720644536476275677287759540408226682781346933309348330780153621220582731665 * 29687252472119760469948518165300598850125230954765534057737225047206273936930264791162336096498962120907708204876127493187150080836316581484220645376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) / ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2))))) = N3.frac (783098830759487235981792428144595403286537471779107926841171213300886020835917480153060253219241061557004150282793945434125577712959887994800450371499) (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1124911593672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((783098830759487235981792428144595403286537471779107926841171213300886020835917480153060253219241061557004150282793945434125577712959887994800450371499 : Int) * 1124911593672 + (1 : Int) * 34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280) * (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 : Int) = (783098830789968543844724981688738549564218332494793611264385626652821677487135301789943392438348592468738687342510063118853444296955553153636500045739 : Int) * 34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 * 1124911593672 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) / ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2))))) + ((q11EdgeS002G026082P01LogUp - q11EdgeS002G026082P01LogDown) / q11EdgeS002G026082P01LogDown)) = N3.frac (783098830789968543844724981688738549564218332494793611264385626652821677487135301789943392438348592468738687342510063118853444296955553153636500045739) (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G026082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((783098830789968543844724981688738549564218332494793611264385626652821677487135301789943392438348592468738687342510063118853444296955553153636500045739 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280) * (3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000 : Int) = (4607909821359125095658158663168436123054156810756868366423161529445590391263984879226931764482987438369911168229575419336676177611954869282972723457446029153593713083 : Int) * 34288776605298323342790538480922191671894641752754191836686494929523246397154455833792498191456301249648402976631927254631158343365945651614274845409280 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) / ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2))))) + ((q11EdgeS002G026082P01LogUp - q11EdgeS002G026082P01LogDown) / q11EdgeS002G026082P01LogDown)) + ((q11EdgeS002G026082P01LogK : Rat) * L2.hi)) = N3.frac (4607909821359125095658158663168436123054156810756868366423161529445590391263984879226931764482987438369911168229575419336676177611954869282972723457446029153593713083) (3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1549357792925 : Int) * 3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000 ≤ (4607909821356218171607682798482098243996487111713964303392416095765293437569228434849413977263810786814424729522946059211782268418109901583843485502444017730174852677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2231696485409998969928816250055132999400406287218188183908790640755758734006766789927983289975501497610261207094391334113974277713515307546824760817957019989261156352 rfl
  have hInt114 : (4607909821356218171607682798482098243996487111713964303392416095765293437569228434849413977263810786814424729522946059211782268418109901583843485502444017730174852677 : Int) * 1099511627776 < ((1549357792925 : Int)+1) * 3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1038336073536450628649688167452247645578559639214821138895326078444685143895689096320843518139151255232489626095756757643910543545596635852058567182042980010738843647 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) / ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2))))) + ((q11EdgeS002G026082P01LogK : Rat) * L2.lo))) = N3.frac (1549357792925) 1099511627776 := root129_rdn_cert (1549357792925 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1549357792927 : Int)-1) * 3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000 < (4607909821359125095658158663168436123054156810756868366423161529445590391263984879226931764482987438369911168229575419336676177611954869282972723457446029153593713083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2157860721023470540026788903573584126436915965924194581607031857531070449494896187429685116126905350586810247139651999388501811510133205846644454335374992049237393407 rfl
  have hInt118 : (4607909821359125095658158663168436123054156810756868366423161529445590391263984879226931764482987438369911168229575419336676177611954869282972723457446029153593713083 : Int) * 1099511627776 ≤ (1549357792927 : Int) * 3270032558946449598578504417507380644978965926433009322804116719200443877902455886248826808114652752842750833190148091757884821259111943398883328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1112171837922979058551715513933796518542049960508814741197084861669373428407559698819141691987747402255940586050496092369383009748978737552238873664625007950762606592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) / ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2))))) + ((q11EdgeS002G026082P01LogUp - q11EdgeS002G026082P01LogDown) / q11EdgeS002G026082P01LogDown)) + ((q11EdgeS002G026082P01LogK : Rat) * L2.hi))) = N3.frac (1549357792927) 1099511627776 := root129_rup_cert (1549357792927 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G026082P01LogPositive.lo = N3.frac (1549357792925) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G026082P01LogPositive.hi = N3.frac (1549357792927) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1549357792925 : Int) * 1099511627776 = (1549357792925 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) / ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2))))) + ((q11EdgeS002G026082P01LogK : Rat) * L2.lo))) = q11EdgeS002G026082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1549357792927 : Int) * 1099511627776 = (1549357792927 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P01LogY * q11EdgeS002G026082P01LogP6) / ((1 : Rat) - (q11EdgeS002G026082P01LogY ^ 2))))) + ((q11EdgeS002G026082P01LogUp - q11EdgeS002G026082P01LogDown) / q11EdgeS002G026082P01LogDown)) + ((q11EdgeS002G026082P01LogK : Rat) * L2.hi))) = q11EdgeS002G026082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G026082P01LogValue : QI := ⟨((1549357792925 : Rat) / 1099511627776), ((1549357792927 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082P01LogValue_exact : logI q11EdgeS002G026082P01LogArgument = q11EdgeS002G026082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082P01LogArgument q11EdgeS002G026082P01LogK q11EdgeS002G026082P01LogPositive q11EdgeS002G026082P01LogValue q11EdgeS002G026082P01LogK_exact q11EdgeS002G026082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P01LogArgument = N3.frac (25921525959794964277368110595835107104777729) (6334057574569424671012952508989094006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6334057574569424671012952508989094006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6334057574569424671012952508989094006249999 rfl
  have hInt7 : (0 : Int) * 6334057574569424671012952508989094006250000 < (25921525959794964277368110595835107104777729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25921525959794964277368110595835107104777728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P01LogPositive.lo = N3.frac (1549357792925) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G026082P01LogPositive.hi = N3.frac (1549357792927) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G026082P01LogValue.lo = N3.frac (1549357792925) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G026082P01LogValue.hi = N3.frac (1549357792927) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1549357792925 : Int) * 1099511627776 = (1549357792925 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G026082P01LogPositive.lo = q11EdgeS002G026082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1549357792927 : Int) * 1099511627776 = (1549357792927 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G026082P01LogPositive.hi = q11EdgeS002G026082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082P01AtanMagnitude : Rat := ((5069700081538941750527 : Rat) / 468686508275000000000)
def q11EdgeS002G026082P01AtanReduced : Rat := ((468686508275000000000 : Rat) / 5069700081538941750527)
def q11EdgeS002G026082P01AtanRatio : Rat := ((468686508275000000000 : Rat) / 5069700081538941750527)
def q11EdgeS002G026082P01AtanDown : Rat := ((101648274521 : Rat) / 1099511627776)
def q11EdgeS002G026082P01AtanUp : Rat := ((50824137261 : Rat) / 549755813888)
def q11EdgeS002G026082P01AtanIndex : Nat := 0
theorem q11EdgeS002G026082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082P01AtanArgument = q11EdgeS002G026082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082P01AtanArgument = N3.frac (5069700081538941750527) (468686508275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (468686508275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468686508274999999999 rfl
  have hInt5 : (0 : Int) * 468686508275000000000 ≤ (5069700081538941750527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5069700081538941750527 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082P01AtanMagnitude = N3.frac (5069700081538941750527) (468686508275000000000) := rfl
  have hInt8 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5069700081538941750527 : Int) * 468686508275000000000 = (5069700081538941750527 : Int) * 468686508275000000000 := rfl
  have hBridge11 : q11EdgeS002G026082P01AtanArgument = q11EdgeS002G026082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082P01AtanMagnitude = q11EdgeS002G026082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G026082P01AtanMagnitude = N3.frac (5069700081538941750527) (468686508275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (468686508275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468686508274999999999 rfl
  have hInt5 : (1 : Int) * 468686508275000000000 < (5069700081538941750527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4601013573263941750526 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5069700081538941750527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5069700081538941750527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 468686508275000000000 * (5069700081538941750527 : Int) = (468686508275000000000 : Int) * 1 * (5069700081538941750527 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082P01AtanMagnitude) = N3.frac (468686508275000000000) (5069700081538941750527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082P01AtanReduced = N3.frac (468686508275000000000) (5069700081538941750527) := rfl
  have hInt14 : (5069700081538941750527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5069700081538941750527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (468686508275000000000 : Int) * 5069700081538941750527 = (468686508275000000000 : Int) * 5069700081538941750527 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082P01AtanMagnitude) = q11EdgeS002G026082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082P01AtanIndex_exact : atIdx q11EdgeS002G026082P01AtanReduced = q11EdgeS002G026082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G026082P01AtanReduced = N3.frac (468686508275000000000) (5069700081538941750527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5069700081538941750527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5069700081538941750526 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (468686508275000000000 : Int) * 8 < (1 : Int) * 5069700081538941750527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320208015338941750526 rfl
  have hBridge13 : q11EdgeS002G026082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082P01AtanIndex]
theorem q11EdgeS002G026082P01AtanRatio_exact : (q11EdgeS002G026082P01AtanReduced - (q11EdgeS002G026082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082P01AtanReduced * ((q11EdgeS002G026082P01AtanIndex : Rat) / 4)) = q11EdgeS002G026082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G026082P01AtanReduced = N3.frac (468686508275000000000) (5069700081538941750527) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5069700081538941750527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5069700081538941750527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((468686508275000000000 : Int) * 1 - (0 : Int) * 5069700081538941750527) * (5069700081538941750527 : Int) = (468686508275000000000 : Int) * 5069700081538941750527 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082P01AtanReduced - ((q11EdgeS002G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (468686508275000000000) (5069700081538941750527) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5069700081538941750527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (468686508275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5069700081538941750527 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082P01AtanReduced * ((q11EdgeS002G026082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082P01AtanReduced * ((q11EdgeS002G026082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5069700081538941750527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5069700081538941750527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (468686508275000000000 : Int) * 1 * (5069700081538941750527 : Int) = (468686508275000000000 : Int) * 5069700081538941750527 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P01AtanReduced - ((q11EdgeS002G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P01AtanReduced * ((q11EdgeS002G026082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (468686508275000000000) (5069700081538941750527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082P01AtanRatio = N3.frac (468686508275000000000) (5069700081538941750527) := rfl
  have hInt35 : (5069700081538941750527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5069700081538941750527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (468686508275000000000 : Int) * 5069700081538941750527 = (468686508275000000000 : Int) * 5069700081538941750527 := rfl
  have hBridge38 : ((q11EdgeS002G026082P01AtanReduced - ((q11EdgeS002G026082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P01AtanReduced * ((q11EdgeS002G026082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082P01AtanDown_exact : rdn q11EdgeS002G026082P01AtanRatio = q11EdgeS002G026082P01AtanDown := by
  have hBridge1 : q11EdgeS002G026082P01AtanRatio = N3.frac (468686508275000000000) (5069700081538941750527) := rfl
  have hInt2 : 0 < (5069700081538941750527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101648274521 : Int) * 5069700081538941750527 ≤ (468686508275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2688508637003207577433 rfl
  have hInt4 : (468686508275000000000 : Int) * 1099511627776 < ((101648274521 : Int)+1) * 5069700081538941750527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2381191444535734173093 rfl
  have hBridge5 : (rdn q11EdgeS002G026082P01AtanRatio) = N3.frac (101648274521) 1099511627776 := root129_rdn_cert (101648274521 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101648274521 : Int) * 1099511627776 = (101648274521 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082P01AtanRatio) = q11EdgeS002G026082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082P01AtanUp_exact : rup q11EdgeS002G026082P01AtanRatio = q11EdgeS002G026082P01AtanUp := by
  have hBridge1 : q11EdgeS002G026082P01AtanRatio = N3.frac (468686508275000000000) (5069700081538941750527) := rfl
  have hInt2 : 0 < (5069700081538941750527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101648274522 : Int)-1) * 5069700081538941750527 < (468686508275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2688508637003207577432 rfl
  have hInt4 : (468686508275000000000 : Int) * 1099511627776 ≤ (101648274522 : Int) * 5069700081538941750527 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381191444535734173094 rfl
  have hBridge5 : (rup q11EdgeS002G026082P01AtanRatio) = N3.frac (101648274522) 1099511627776 := root129_rup_cert (101648274522 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P01AtanUp = N3.frac (50824137261) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101648274522 : Int) * 549755813888 = (50824137261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082P01AtanRatio) = q11EdgeS002G026082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082P01AtanH0 : Rat := ((8922135118991385286547323407148941331351560749454657106856971158223894552846199591963773974899638792494191296007034593354293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G026082P01AtanH1 : Rat := ((2454490535566732505614854662133127272752528290527142166032704855680824640364015813059154132165331067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G026082P01AtanH2 : Rat := ((1216999472248962095077186160002593187460541433769570182966099595210263118293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G026082P01AtanH3 : Rat := ((143733575381268089233556898210382729455495628294495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G026082P01AtanH4 : Rat := ((13205192670343051721752967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G026082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P01AtanP1 : Rat := ((10332371713096577779441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G026082P01AtanP2 : Rat := ((106757905217598309401810409972347754442272481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G026082P01AtanP3 : Rat := ((1103062360019758323283576223624361572618813462460207372636841863121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G026082P01AtanP4 : Rat := ((11397250326449704333907189406203921050033728836742249716491558529039281308320295449895361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G026082P01AtanP5 : Rat := ((117760626880089661905137875381734410923290331572907550631865343438814825775894150354121548218467343041187073201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G026082P01AtanP6 : Rat := ((1216746570092358925422039468280930369895835724448490368125456775008248283416917571123319564723719962382177294622565814647426499860641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G026082P01AtanH6_exact : hsum (-q11EdgeS002G026082P01AtanDown ^ 2) 6 0 = q11EdgeS002G026082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge8 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (-10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082P01AtanH5_exact : hsum (-q11EdgeS002G026082P01AtanDown ^ 2) 5 1 = q11EdgeS002G026082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge8 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (-10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10332371713096577779441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH6)) = q11EdgeS002G026082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P01AtanDown ^ 2) 5 0 q11EdgeS002G026082P01AtanH6 q11EdgeS002G026082P01AtanH5 q11EdgeS002G026082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0daf14bfc1740439 : q11EdgeS002G026082P01AtanH4 = N3.frac (13205192670343051721752967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanH4_exact : hsum (-q11EdgeS002G026082P01AtanDown ^ 2) 4 2 = q11EdgeS002G026082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge8 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (-10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P01AtanH4 = N3.frac (13205192670343051721752967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0daf14bfc1740439
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10332371713096577779441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10332371713096577779441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH5) = N3.frac (-10332371713096577779441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10332371713096577779441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13205192670343051721752967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH5)) = N3.frac (13205192670343051721752967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13205192670343051721752967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13205192670343051721752967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH5)) = q11EdgeS002G026082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P01AtanDown ^ 2) 4 1 q11EdgeS002G026082P01AtanH5 q11EdgeS002G026082P01AtanH4 q11EdgeS002G026082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fce9831ae2fb6b95 : q11EdgeS002G026082P01AtanH3 = N3.frac (143733575381268089233556898210382729455495628294495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanH3_exact : hsum (-q11EdgeS002G026082P01AtanDown ^ 2) 3 3 = q11EdgeS002G026082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge8 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (-10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P01AtanH3 = N3.frac (143733575381268089233556898210382729455495628294495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fce9831ae2fb6b95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P01AtanH4 = N3.frac (13205192670343051721752967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0daf14bfc1740439
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10332371713096577779441 : Int) * (13205192670343051721752967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-136440959213042809801128604075612784348813351447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH4) = N3.frac (-136440959213042809801128604075612784348813351447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-136440959213042809801128604075612784348813351447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143733575381268089233556898210382729455495628294495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH4)) = N3.frac (143733575381268089233556898210382729455495628294495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143733575381268089233556898210382729455495628294495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143733575381268089233556898210382729455495628294495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH4)) = q11EdgeS002G026082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P01AtanDown ^ 2) 3 2 q11EdgeS002G026082P01AtanH4 q11EdgeS002G026082P01AtanH3 q11EdgeS002G026082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b870d405c64244fe : q11EdgeS002G026082P01AtanH2 = N3.frac (1216999472248962095077186160002593187460541433769570182966099595210263118293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanH2_exact : hsum (-q11EdgeS002G026082P01AtanDown ^ 2) 2 4 = q11EdgeS002G026082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge8 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (-10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P01AtanH2 = N3.frac (1216999472248962095077186160002593187460541433769570182966099595210263118293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b870d405c64244fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P01AtanH3 = N3.frac (143733575381268089233556898210382729455495628294495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fce9831ae2fb6b95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10332371713096577779441 : Int) * (143733575381268089233556898210382729455495628294495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1485108728491649064807801602449868801580981353046751002434700457104477295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH3) = N3.frac (-1485108728491649064807801602449868801580981353046751002434700457104477295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1485108728491649064807801602449868801580981353046751002434700457104477295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216999472248962095077186160002593187460541433769570182966099595210263118293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH3)) = N3.frac (1216999472248962095077186160002593187460541433769570182966099595210263118293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216999472248962095077186160002593187460541433769570182966099595210263118293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216999472248962095077186160002593187460541433769570182966099595210263118293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH3)) = q11EdgeS002G026082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P01AtanDown ^ 2) 2 3 q11EdgeS002G026082P01AtanH3 q11EdgeS002G026082P01AtanH2 q11EdgeS002G026082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aa58e3b301d7050e : q11EdgeS002G026082P01AtanH1 = N3.frac (2454490535566732505614854662133127272752528290527142166032704855680824640364015813059154132165331067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanH1_exact : hsum (-q11EdgeS002G026082P01AtanDown ^ 2) 1 5 = q11EdgeS002G026082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge8 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (-10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P01AtanH1 = N3.frac (2454490535566732505614854662133127272752528290527142166032704855680824640364015813059154132165331067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa58e3b301d7050e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P01AtanH2 = N3.frac (1216999472248962095077186160002593187460541433769570182966099595210263118293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b870d405c64244fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10332371713096577779441 : Int) * (1216999472248962095077186160002593187460541433769570182966099595210263118293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12574490921918639551395408492705419613595432794791783256128201353839142912624022217367078246414213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH2) = N3.frac (-12574490921918639551395408492705419613595432794791783256128201353839142912624022217367078246414213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12574490921918639551395408492705419613595432794791783256128201353839142912624022217367078246414213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454490535566732505614854662133127272752528290527142166032704855680824640364015813059154132165331067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH2)) = N3.frac (2454490535566732505614854662133127272752528290527142166032704855680824640364015813059154132165331067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454490535566732505614854662133127272752528290527142166032704855680824640364015813059154132165331067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454490535566732505614854662133127272752528290527142166032704855680824640364015813059154132165331067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH2)) = q11EdgeS002G026082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P01AtanDown ^ 2) 1 4 q11EdgeS002G026082P01AtanH2 q11EdgeS002G026082P01AtanH1 q11EdgeS002G026082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4c05676d304a6776 : q11EdgeS002G026082P01AtanH0 = N3.frac (8922135118991385286547323407148941331351560749454657106856971158223894552846199591963773974899638792494191296007034593354293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanH0_exact : hsum (-q11EdgeS002G026082P01AtanDown ^ 2) 0 6 = q11EdgeS002G026082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge8 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (-10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P01AtanH0 = N3.frac (8922135118991385286547323407148941331351560749454657106856971158223894552846199591963773974899638792494191296007034593354293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c05676d304a6776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P01AtanH1 = N3.frac (2454490535566732505614854662133127272752528290527142166032704855680824640364015813059154132165331067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa58e3b301d7050e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10332371713096577779441 : Int) * (2454490535566732505614854662133127272752528290527142166032704855680824640364015813059154132165331067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25360708579752976610436523841494813200869822698602365101263512189449457442155147427947174216038793431213194878535471193547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH1) = N3.frac (-25360708579752976610436523841494813200869822698602365101263512189449457442155147427947174216038793431213194878535471193547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25360708579752976610436523841494813200869822698602365101263512189449457442155147427947174216038793431213194878535471193547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922135118991385286547323407148941331351560749454657106856971158223894552846199591963773974899638792494191296007034593354293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH1)) = N3.frac (8922135118991385286547323407148941331351560749454657106856971158223894552846199591963773974899638792494191296007034593354293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922135118991385286547323407148941331351560749454657106856971158223894552846199591963773974899638792494191296007034593354293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922135118991385286547323407148941331351560749454657106856971158223894552846199591963773974899638792494191296007034593354293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P01AtanDown ^ 2)) * q11EdgeS002G026082P01AtanH1)) = q11EdgeS002G026082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P01AtanDown ^ 2) 0 5 q11EdgeS002G026082P01AtanH1 q11EdgeS002G026082P01AtanH0 q11EdgeS002G026082P01AtanH1_exact hBridge33
theorem q11EdgeS002G026082P01AtanP0_exact : (q11EdgeS002G026082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G026082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_529da706177f6f3d : q11EdgeS002G026082P01AtanP1 = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanP1_exact : (q11EdgeS002G026082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G026082P01AtanP1 = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_529da706177f6f3d
  have hBridge2 : q11EdgeS002G026082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge10 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10332371713096577779441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P01AtanP0 * (q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10332371713096577779441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10332371713096577779441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P01AtanP0 * (q11EdgeS002G026082P01AtanDown ^ 2)) = q11EdgeS002G026082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01AtanDown ^ 2) 0 q11EdgeS002G026082P01AtanP0 q11EdgeS002G026082P01AtanP1 q11EdgeS002G026082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b3e4c07cddee8501 : q11EdgeS002G026082P01AtanP2 = N3.frac (106757905217598309401810409972347754442272481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanP2_exact : (q11EdgeS002G026082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G026082P01AtanP2 = N3.frac (106757905217598309401810409972347754442272481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3e4c07cddee8501
  have hBridge2 : q11EdgeS002G026082P01AtanP1 = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_529da706177f6f3d
  have hBridge3 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge10 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10332371713096577779441 : Int) * (10332371713096577779441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (106757905217598309401810409972347754442272481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P01AtanP1 * (q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (106757905217598309401810409972347754442272481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106757905217598309401810409972347754442272481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (106757905217598309401810409972347754442272481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P01AtanP1 * (q11EdgeS002G026082P01AtanDown ^ 2)) = q11EdgeS002G026082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01AtanDown ^ 2) 1 q11EdgeS002G026082P01AtanP1 q11EdgeS002G026082P01AtanP2 q11EdgeS002G026082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d82415954c631dc3 : q11EdgeS002G026082P01AtanP3 = N3.frac (1103062360019758323283576223624361572618813462460207372636841863121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanP3_exact : (q11EdgeS002G026082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G026082P01AtanP3 = N3.frac (1103062360019758323283576223624361572618813462460207372636841863121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d82415954c631dc3
  have hBridge2 : q11EdgeS002G026082P01AtanP2 = N3.frac (106757905217598309401810409972347754442272481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3e4c07cddee8501
  have hBridge3 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge10 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106757905217598309401810409972347754442272481 : Int) * (10332371713096577779441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1103062360019758323283576223624361572618813462460207372636841863121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P01AtanP2 * (q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (1103062360019758323283576223624361572618813462460207372636841863121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1103062360019758323283576223624361572618813462460207372636841863121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1103062360019758323283576223624361572618813462460207372636841863121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P01AtanP2 * (q11EdgeS002G026082P01AtanDown ^ 2)) = q11EdgeS002G026082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01AtanDown ^ 2) 2 q11EdgeS002G026082P01AtanP2 q11EdgeS002G026082P01AtanP3 q11EdgeS002G026082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9c6f35192c7e4270 : q11EdgeS002G026082P01AtanP4 = N3.frac (11397250326449704333907189406203921050033728836742249716491558529039281308320295449895361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanP4_exact : (q11EdgeS002G026082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G026082P01AtanP4 = N3.frac (11397250326449704333907189406203921050033728836742249716491558529039281308320295449895361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c6f35192c7e4270
  have hBridge2 : q11EdgeS002G026082P01AtanP3 = N3.frac (1103062360019758323283576223624361572618813462460207372636841863121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d82415954c631dc3
  have hBridge3 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge10 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1103062360019758323283576223624361572618813462460207372636841863121 : Int) * (10332371713096577779441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11397250326449704333907189406203921050033728836742249716491558529039281308320295449895361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P01AtanP3 * (q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (11397250326449704333907189406203921050033728836742249716491558529039281308320295449895361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11397250326449704333907189406203921050033728836742249716491558529039281308320295449895361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11397250326449704333907189406203921050033728836742249716491558529039281308320295449895361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P01AtanP3 * (q11EdgeS002G026082P01AtanDown ^ 2)) = q11EdgeS002G026082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01AtanDown ^ 2) 3 q11EdgeS002G026082P01AtanP3 q11EdgeS002G026082P01AtanP4 q11EdgeS002G026082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a22eb730a6cf93aa : q11EdgeS002G026082P01AtanP5 = N3.frac (117760626880089661905137875381734410923290331572907550631865343438814825775894150354121548218467343041187073201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanP5_exact : (q11EdgeS002G026082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G026082P01AtanP5 = N3.frac (117760626880089661905137875381734410923290331572907550631865343438814825775894150354121548218467343041187073201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a22eb730a6cf93aa
  have hBridge2 : q11EdgeS002G026082P01AtanP4 = N3.frac (11397250326449704333907189406203921050033728836742249716491558529039281308320295449895361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c6f35192c7e4270
  have hBridge3 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge10 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11397250326449704333907189406203921050033728836742249716491558529039281308320295449895361 : Int) * (10332371713096577779441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (117760626880089661905137875381734410923290331572907550631865343438814825775894150354121548218467343041187073201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P01AtanP4 * (q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (117760626880089661905137875381734410923290331572907550631865343438814825775894150354121548218467343041187073201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117760626880089661905137875381734410923290331572907550631865343438814825775894150354121548218467343041187073201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (117760626880089661905137875381734410923290331572907550631865343438814825775894150354121548218467343041187073201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P01AtanP4 * (q11EdgeS002G026082P01AtanDown ^ 2)) = q11EdgeS002G026082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01AtanDown ^ 2) 4 q11EdgeS002G026082P01AtanP4 q11EdgeS002G026082P01AtanP5 q11EdgeS002G026082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3fb098ed10bd3065 : q11EdgeS002G026082P01AtanP6 = N3.frac (1216746570092358925422039468280930369895835724448490368125456775008248283416917571123319564723719962382177294622565814647426499860641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanP6_exact : (q11EdgeS002G026082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G026082P01AtanP6 = N3.frac (1216746570092358925422039468280930369895835724448490368125456775008248283416917571123319564723719962382177294622565814647426499860641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3fb098ed10bd3065
  have hBridge2 : q11EdgeS002G026082P01AtanP5 = N3.frac (117760626880089661905137875381734410923290331572907550631865343438814825775894150354121548218467343041187073201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a22eb730a6cf93aa
  have hBridge3 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101648274521 : Int) * (101648274521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10332371713096577779441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P01AtanDown ^ 2) = (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanDown) := pow_two q11EdgeS002G026082P01AtanDown
  have hBridge10 : (q11EdgeS002G026082P01AtanDown ^ 2) = N3.frac (10332371713096577779441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117760626880089661905137875381734410923290331572907550631865343438814825775894150354121548218467343041187073201 : Int) * (10332371713096577779441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1216746570092358925422039468280930369895835724448490368125456775008248283416917571123319564723719962382177294622565814647426499860641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P01AtanP5 * (q11EdgeS002G026082P01AtanDown ^ 2)) = N3.frac (1216746570092358925422039468280930369895835724448490368125456775008248283416917571123319564723719962382177294622565814647426499860641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1216746570092358925422039468280930369895835724448490368125456775008248283416917571123319564723719962382177294622565814647426499860641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1216746570092358925422039468280930369895835724448490368125456775008248283416917571123319564723719962382177294622565814647426499860641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P01AtanP5 * (q11EdgeS002G026082P01AtanDown ^ 2)) = q11EdgeS002G026082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P01AtanDown ^ 2) 5 q11EdgeS002G026082P01AtanP5 q11EdgeS002G026082P01AtanP6 q11EdgeS002G026082P01AtanP5_exact hBridge19
def q11EdgeS002G026082P01AtanSeries : QI := ⟨((14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199 : Rat) / (45045 * 2 ^ 520)), ((14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G026082P01AtanShifted : QI := ⟨((14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199 : Rat) / (45045 * 2 ^ 520)), ((14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G026082P01AtanPositive : QI := ⟨((4360416735187136954806959421087120254327687170342035844713853988530889650126536951036433101073119573372298569949899635138027072375943141036111082442794335119765080107317874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4360416735189835400469161187732816634532797056739827993510783912151408581787309472465586244131007649595048346456145827231790836790296868118538089976729774330637606138066874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G026082P01AtanValue : QI := ⟨((812874331345 : Rat) / 549755813888), ((406437165673 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a3010da1f5b13ecd : q11EdgeS002G026082P01AtanSeries.lo = N3.frac (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_621b7d3bd0fa11dc : q11EdgeS002G026082P01AtanSeries.hi = N3.frac (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanSeries_exact : atser q11EdgeS002G026082P01AtanRatio = q11EdgeS002G026082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082P01AtanRatio q11EdgeS002G026082P01AtanDown q11EdgeS002G026082P01AtanUp q11EdgeS002G026082P01AtanH0 q11EdgeS002G026082P01AtanP6 q11EdgeS002G026082P01AtanSeries
    q11EdgeS002G026082P01AtanDown_exact q11EdgeS002G026082P01AtanUp_exact q11EdgeS002G026082P01AtanH0_exact q11EdgeS002G026082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P01AtanDown = N3.frac (101648274521) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082P01AtanUp = N3.frac (50824137261) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G026082P01AtanH0 = N3.frac (8922135118991385286547323407148941331351560749454657106856971158223894552846199591963773974899638792494191296007034593354293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c05676d304a6776
  have hBridge7 : q11EdgeS002G026082P01AtanP6 = N3.frac (1216746570092358925422039468280930369895835724448490368125456775008248283416917571123319564723719962382177294622565814647426499860641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3fb098ed10bd3065
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101648274521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101648274521 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (101648274521 : Int) * (8922135118991385286547323407148941331351560749454657106856971158223894552846199591963773974899638792494191296007034593354293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (906919639888691332241042577947644642383746671022375486639721035773721760289467038015491882487793847403190511154411823492420777077868653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanH0) = N3.frac (906919639888691332241042577947644642383746671022375486639721035773721760289467038015491882487793847403190511154411823492420777077868653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101648274521 : Int) * (1216746570092358925422039468280930369895835724448490368125456775008248283416917571123319564723719962382177294622565814647426499860641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (123680189379233268375764033655516882188457983893459060263240778434557753552089849165171729459846914256551350761487667008671611684004604611027961 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanP6) = N3.frac (123680189379233268375764033655516882188457983893459060263240778434557753552089849165171729459846914256551350761487667008671611684004604611027961) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (123680189379233268375764033655516882188457983893459060263240778434557753552089849165171729459846914256551350761487667008671611684004604611027961 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (123680189379233268375764033655516882188457983893459060263240778434557753552089849165171729459846914256551350761487667008671611684004604611027961 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanP6) / (13 : Rat)) = N3.frac (123680189379233268375764033655516882188457983893459060263240778434557753552089849165171729459846914256551350761487667008671611684004604611027961) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((906919639888691332241042577947644642383746671022375486639721035773721760289467038015491882487793847403190511154411823492420777077868653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (123680189379233268375764033655516882188457983893459060263240778434557753552089849165171729459846914256551350761487667008671611684004604611027961 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanH0) - ((q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanP6) / (13 : Rat))) = N3.frac (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((906919639888691332241042577947644642383746671022375486639721035773721760289467038015491882487793847403190511154411823492420777077868653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (123680189379233268375764033655516882188457983893459060263240778434557753552089849165171729459846914256551350761487667008671611684004604611027961 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14253181396701955148801257552970886086420891130343863724967340790351904036863271832383135790252880117890874134945055668406047564786867209917458188074083958596929 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanH0) + ((q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanP6) / (13 : Rat))) = N3.frac (14253181396701955148801257552970886086420891130343863724967340790351904036863271832383135790252880117890874134945055668406047564786867209917458188074083958596929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50824137261 : Int) * 1099511627776 - (101648274521 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G026082P01AtanUp - q11EdgeS002G026082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14253181396701955148801257552970886086420891130343863724967340790351904036863271832383135790252880117890874134945055668406047564786867209917458188074083958596929 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanH0) + ((q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P01AtanUp - q11EdgeS002G026082P01AtanDown)) = N3.frac (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082P01AtanSeries.lo = N3.frac (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3010da1f5b13ecd
  have hBridge52 : q11EdgeS002G026082P01AtanSeries.hi = N3.frac (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_621b7d3bd0fa11dc
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanH0) - ((q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanP6) / (13 : Rat))) = q11EdgeS002G026082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanH0) + ((q11EdgeS002G026082P01AtanDown * q11EdgeS002G026082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P01AtanUp - q11EdgeS002G026082P01AtanDown)) = q11EdgeS002G026082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0bb8fcc965bc0e6e : q11EdgeS002G026082P01AtanShifted.lo = N3.frac (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_804ef57a24f4c202 : q11EdgeS002G026082P01AtanShifted.hi = N3.frac (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanShifted_exact : atanS q11EdgeS002G026082P01AtanReduced = q11EdgeS002G026082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082P01AtanReduced q11EdgeS002G026082P01AtanRatio q11EdgeS002G026082P01AtanIndex q11EdgeS002G026082P01AtanSeries q11EdgeS002G026082P01AtanShifted
    q11EdgeS002G026082P01AtanIndex_exact q11EdgeS002G026082P01AtanRatio_exact q11EdgeS002G026082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P01AtanSeries.lo = N3.frac (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3010da1f5b13ecd
  have hBridge5 : q11EdgeS002G026082P01AtanSeries.hi = N3.frac (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_621b7d3bd0fa11dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082P01AtanSeries.lo) = N3.frac (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082P01AtanSeries.hi) = N3.frac (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082P01AtanShifted.lo = N3.frac (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bb8fcc965bc0e6e
  have hBridge17 : q11EdgeS002G026082P01AtanShifted.hi = N3.frac (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_804ef57a24f4c202
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082P01AtanSeries.lo) = q11EdgeS002G026082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082P01AtanSeries.hi) = q11EdgeS002G026082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cf357eb41d34447f : q11EdgeS002G026082P01AtanPositive.lo = N3.frac (4360416735187136954806959421087120254327687170342035844713853988530889650126536951036433101073119573372298569949899635138027072375943141036111082442794335119765080107317874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8342718714bbf4fd : q11EdgeS002G026082P01AtanPositive.hi = N3.frac (4360416735189835400469161187732816634532797056739827993510783912151408581787309472465586244131007649595048346456145827231790836790296868118538089976729774330637606138066874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P01AtanPositive_exact : atanP q11EdgeS002G026082P01AtanMagnitude = q11EdgeS002G026082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082P01AtanMagnitude q11EdgeS002G026082P01AtanReduced q11EdgeS002G026082P01AtanShifted q11EdgeS002G026082P01AtanPositive
    q11EdgeS002G026082P01AtanReduced_exact q11EdgeS002G026082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P01AtanMagnitude = N3.frac (5069700081538941750527) (468686508275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (468686508275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468686508274999999999 rfl
  have hInt7 : (1 : Int) * 468686508275000000000 < (5069700081538941750527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4601013573263941750526 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082P01AtanShifted.lo = N3.frac (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bb8fcc965bc0e6e
  have hBridge24 : q11EdgeS002G026082P01AtanShifted.hi = N3.frac (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_804ef57a24f4c202
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14253181396842574312250241423033470133636924306586309328303684415842354762109596702358272132611199306303369130785950072518411326115192663981931728885705799574849 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4360416735187136954806959421087120254327687170342035844713853988530889650126536951036433101073119573372298569949899635138027072375943141036111082442794335119765080107317874307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P01AtanShifted.hi) = N3.frac (4360416735187136954806959421087120254327687170342035844713853988530889650126536951036433101073119573372298569949899635138027072375943141036111082442794335119765080107317874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14253181396701098045088859466421042041667658398350297711138959119064279778268720347151019807598165477805717395829257767545270455254497115648488036164129534827199 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4360416735189835400469161187732816634532797056739827993510783912151408581787309472465586244131007649595048346456145827231790836790296868118538089976729774330637606138066874749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P01AtanShifted.lo) = N3.frac (4360416735189835400469161187732816634532797056739827993510783912151408581787309472465586244131007649595048346456145827231790836790296868118538089976729774330637606138066874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082P01AtanPositive.lo = N3.frac (4360416735187136954806959421087120254327687170342035844713853988530889650126536951036433101073119573372298569949899635138027072375943141036111082442794335119765080107317874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf357eb41d34447f
  have hBridge46 : q11EdgeS002G026082P01AtanPositive.hi = N3.frac (4360416735189835400469161187732816634532797056739827993510783912151408581787309472465586244131007649595048346456145827231790836790296868118538089976729774330637606138066874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8342718714bbf4fd
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4360416735187136954806959421087120254327687170342035844713853988530889650126536951036433101073119573372298569949899635138027072375943141036111082442794335119765080107317874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4360416735187136954806959421087120254327687170342035844713853988530889650126536951036433101073119573372298569949899635138027072375943141036111082442794335119765080107317874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P01AtanShifted.hi) = q11EdgeS002G026082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4360416735189835400469161187732816634532797056739827993510783912151408581787309472465586244131007649595048346456145827231790836790296868118538089976729774330637606138066874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4360416735189835400469161187732816634532797056739827993510783912151408581787309472465586244131007649595048346456145827231790836790296868118538089976729774330637606138066874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P01AtanShifted.lo) = q11EdgeS002G026082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082P01AtanValue_exact : atanI q11EdgeS002G026082P01AtanArgument = q11EdgeS002G026082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082P01AtanArgument q11EdgeS002G026082P01AtanMagnitude q11EdgeS002G026082P01AtanPositive q11EdgeS002G026082P01AtanValue
    q11EdgeS002G026082P01AtanMagnitude_exact q11EdgeS002G026082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P01AtanArgument = N3.frac (5069700081538941750527) (468686508275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (468686508275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468686508274999999999 rfl
  have hInt7 : (0 : Int) * 468686508275000000000 ≤ (5069700081538941750527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5069700081538941750527 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P01AtanPositive.lo = N3.frac (4360416735187136954806959421087120254327687170342035844713853988530889650126536951036433101073119573372298569949899635138027072375943141036111082442794335119765080107317874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf357eb41d34447f
  have hBridge10 : q11EdgeS002G026082P01AtanPositive.hi = N3.frac (4360416735189835400469161187732816634532797056739827993510783912151408581787309472465586244131007649595048346456145827231790836790296868118538089976729774330637606138066874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8342718714bbf4fd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1625748662690 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4360416735187136954806959421087120254327687170342035844713853988530889650126536951036433101073119573372298569949899635138027072375943141036111082442794335119765080107317874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153326611204621815747058592989604002873789223843839278265749244490827359448411128725250533393752706451536952817589887255733639487748347317323181794827843520112748749737951232 rfl
  have hInt13 : (4360416735187136954806959421087120254327687170342035844713853988530889650126536951036433101073119573372298569949899635138027072375943141036111082442794335119765080107317874307 : Int) * 1099511627776 < ((1625748662690 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2795670987449012394947824004882380073358183595436357790579747949026979577732560177769087492782654348725696860912928980716470186934439803284420488710440994879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G026082P01AtanPositive.lo) = N3.frac (1625748662690) 1099511627776 := root129_rdn_cert (1625748662690 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1625748662692 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4360416735189835400469161187732816634532797056739827993510783912151408581787309472465586244131007649595048346456145827231790836790296868118538089976729774330637606138066874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 171301395063538285804706459508975872828702980788862600820373915133518504487454006996025391714113980397256039502849248914979616517334575057549837329507018425878453218101428223 rfl
  have hInt17 : (4360416735189835400469161187732816634532797056739827993510783912151408581787309472465586244131007649595048346456145827231790836790296868118538089976729774330637606138066874749 : Int) * 1099511627776 ≤ (1625748662692 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2777696203590095924890176138363008203403269838491334468025123278384288432693517299498312634462293074779977774227669619057224209904853575544193833175761819974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G026082P01AtanPositive.hi) = N3.frac (1625748662692) 1099511627776 := root129_rup_cert (1625748662692 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082P01AtanValue.lo = N3.frac (812874331345) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G026082P01AtanValue.hi = N3.frac (406437165673) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1625748662690 : Int) * 549755813888 = (812874331345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082P01AtanPositive.lo) = q11EdgeS002G026082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1625748662692 : Int) * 274877906944 = (406437165673 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082P01AtanPositive.hi) = q11EdgeS002G026082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082P01 : EV := ⟨⟨((-175789445445 : Rat) / 549755813888), ((-351578890887 : Rat) / 1099511627776)⟩, ⟨((1549357792925 : Rat) / 2199023255552), ((1549357792927 : Rat) / 2199023255552)⟩, ⟨((812874331345 : Rat) / 549755813888), ((406437165673 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G026082P01AtU_exact : edge q11EdgeS002G026082P01U q11EdgeS002G026082Y = q11EdgeS002G026082P01 := by
  refine q11Edge082_exact q11EdgeS002G026082P01U q11EdgeS002G026082Y q11EdgeS002G026082P01LogArgument q11EdgeS002G026082P01AtanArgument q11EdgeS002G026082P01LogValue q11EdgeS002G026082P01AtanValue q11EdgeS002G026082P01
    q11EdgeS002G026082P01LogArgument_exact q11EdgeS002G026082P01AtanArgument_exact q11EdgeS002G026082P01LogValue_exact q11EdgeS002G026082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P01U = N3.frac (5069700081538941750527) (2516755366452890802500) := rfl
  have hBridge5 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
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
  have hInt17 : 0 < (2516755366452890802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2516755366452890802499 rfl
  have hInt18 : (0 : Int) * 2516755366452890802500 ≤ (5069700081538941750527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5069700081538941750527 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082P01LogValue.lo = N3.frac (1549357792925) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G026082P01LogValue.hi = N3.frac (1549357792927) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1549357792925 : Int) * (2199023255552 : Int) = (1549357792925 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.lo) = N3.frac (1549357792925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1549357792927 : Int) * (2199023255552 : Int) = (1549357792927 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.hi) = N3.frac (1549357792927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082P01AtanValue.lo = N3.frac (812874331345) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G026082P01AtanValue.hi = N3.frac (406437165673) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1549357792925 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-649665462627 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.lo) - (1 : Rat)) = N3.frac (-649665462627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5069700081538941750527 : Int) * (-649665462627 : Int) * (5534403579365202698955107860480000 : Int) = (-3293609048853136214472128676054429 : Int) * 2516755366452890802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3293609048853136214472128676054429) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (812874331345 : Int) * (4323752796379064608558678016 : Int) = (1190572600076448232437109375 : Int) * 1006702146581156321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082P01AtanValue.lo) = N3.frac (1190572600076448232437109375) (4323752796379064608558678016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3293609048853136214472128676054429 : Int) * 4323752796379064608558678016 + (1190572600076448232437109375 : Int) * 5534403579365202698955107860480000) * (5534403579365202698955107860480000 : Int) = (-1769676120755282476952628676054429 : Int) * 5534403579365202698955107860480000 * 4323752796379064608558678016 := rfl
  have hBridge57 : ((q11EdgeS002G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P01AtanValue.lo)) = N3.frac (-1769676120755282476952628676054429) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1549357792927 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-649665462625 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.hi) - (1 : Rat)) = N3.frac (-649665462625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44275228634921621591640862883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5069700081538941750527 : Int) * (-649665462625 : Int) * (44275228634921621591640862883840 : Int) = (-26348872390743974514472406340427 : Int) * 2516755366452890802500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.hi) - (1 : Rat))) = N3.frac (-26348872390743974514472406340427) (44275228634921621591640862883840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (127169199893501900251725824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (406437165673 : Int) * (127169199893501900251725824 : Int) = (35016841178762143463984375 : Int) * 1006702146581156321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082P01AtanValue.hi) = N3.frac (35016841178762143463984375) (127169199893501900251725824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44275228634921621591640862883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (127169199893501900251725824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44275228634921621591640862883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-26348872390743974514472406340427 : Int) * 127169199893501900251725824 + (35016841178762143463984375 : Int) * 44275228634921621591640862883840) * (44275228634921621591640862883840 : Int) = (-14157408965946146646051606340427 : Int) * 44275228634921621591640862883840 * 127169199893501900251725824 := rfl
  have hBridge77 : ((q11EdgeS002G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P01AtanValue.hi)) = N3.frac (-14157408965946146646051606340427) (44275228634921621591640862883840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5534403579365202698955107860480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-351578890890 : Int) * 5534403579365202698955107860480000 ≤ (-1769676120755282476952628676054429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2906280373797423837178240062980096 rfl
  have hInt80 : (-1769676120755282476952628676054429 : Int) * 1099511627776 < ((-351578890890 : Int)+1) * 5534403579365202698955107860480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2628123205567778861776867797499903 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P01AtanValue.lo))) = N3.frac (-351578890890) 1099511627776 := root129_rdn_cert (-351578890890 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44275228634921621591640862883840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-351578890887 : Int)-1) * 44275228634921621591640862883840 < (-14157408965946146646051606340427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40377333244523214057299213549567 rfl
  have hInt84 : (-14157408965946146646051606340427 : Int) * 1099511627776 ≤ (-351578890887 : Int) * 44275228634921621591640862883840 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3897895390398407534341649334272 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P01AtanValue.hi))) = N3.frac (-351578890887) 1099511627776 := root129_rup_cert (-351578890887 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082P01.g.lo = N3.frac (-175789445445) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-351578890890 : Int) * 549755813888 = (-175789445445 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P01AtanValue.lo))) = q11EdgeS002G026082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082P01.g.hi = N3.frac (-351578890887) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-351578890887 : Int) * 1099511627776 = (-351578890887 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P01AtanValue.hi))) = q11EdgeS002G026082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082P01.l.lo = N3.frac (1549357792925) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1549357792925 : Int) * 2199023255552 = (1549357792925 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.lo) = q11EdgeS002G026082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082P01.l.hi = N3.frac (1549357792927) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1549357792927 : Int) * 2199023255552 = (1549357792927 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P01LogValue.hi) = q11EdgeS002G026082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082P01.a.lo = N3.frac (812874331345) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (812874331345 : Int) * 549755813888 = (812874331345 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G026082P01AtanValue.lo = q11EdgeS002G026082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082P01.a.hi = N3.frac (406437165673) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (406437165673 : Int) * 274877906944 = (406437165673 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G026082P01AtanValue.hi = q11EdgeS002G026082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082P01_exact : edge (q11EdgeS002G026082X - pinnedEdge 1) q11EdgeS002G026082Y = q11EdgeS002G026082P01 := by
  rw [q11EdgeS002G026082P01U_exact]
  exact q11EdgeS002G026082P01AtU_exact

end Li2Lean.P0.Q11Data
end
