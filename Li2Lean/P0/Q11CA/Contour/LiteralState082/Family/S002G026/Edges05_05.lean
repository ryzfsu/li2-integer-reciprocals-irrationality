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
def q11EdgeS002G026082P05U : Rat := ((3811322398312496349277 : Rat) / 2516755366452890802500)
def q11EdgeS002G026082P05LogArgument : Rat := ((14745845466917530718158601380803452778422729 : Rat) / 6334057574569424671012952508989094006250000)
def q11EdgeS002G026082P05AtanArgument : Rat := ((3811322398312496349277 : Rat) / 468686508275000000000)
theorem q11EdgeS002G026082P05U_exact : q11EdgeS002G026082X - pinnedEdge 5 = q11EdgeS002G026082P05U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 32 - (28 : Int) * 5033510732905781605000) * (2516755366452890802500 : Int) = (3811322398312496349277 : Int) * 5033510732905781605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G026082X - pinnedEdge 5) = N3.frac (3811322398312496349277) (2516755366452890802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082P05U = N3.frac (3811322398312496349277) (2516755366452890802500) := rfl
  have hInt9 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3811322398312496349277 : Int) * 2516755366452890802500 = (3811322398312496349277 : Int) * 2516755366452890802500 := rfl
  have hBridge12 : (q11EdgeS002G026082X - pinnedEdge 5) = q11EdgeS002G026082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082P05LogArgument_exact : q11EdgeS002G026082P05U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082P05LogArgument := by
  have hBridge1 : q11EdgeS002G026082P05U = N3.frac (3811322398312496349277) (2516755366452890802500) := rfl
  have hInt2 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3811322398312496349277 : Int) * (3811322398312496349277 : Int) * (6334057574569424671012952508989094006250000 : Int) = (14526178423878519074682976380803452778422729 : Int) * 2516755366452890802500 * 2516755366452890802500 := rfl
  have hBridge6 : (q11EdgeS002G026082P05U * q11EdgeS002G026082P05U) = N3.frac (14526178423878519074682976380803452778422729) (6334057574569424671012952508989094006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05U ^ 2) = (q11EdgeS002G026082P05U * q11EdgeS002G026082P05U) := pow_two q11EdgeS002G026082P05U
  have hBridge8 : (q11EdgeS002G026082P05U ^ 2) = N3.frac (14526178423878519074682976380803452778422729) (6334057574569424671012952508989094006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14526178423878519074682976380803452778422729 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 6334057574569424671012952508989094006250000) * (6334057574569424671012952508989094006250000 : Int) = (14745845466917530718158601380803452778422729 : Int) * 6334057574569424671012952508989094006250000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082P05U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (14745845466917530718158601380803452778422729) (6334057574569424671012952508989094006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082P05LogArgument = N3.frac (14745845466917530718158601380803452778422729) (6334057574569424671012952508989094006250000) := rfl
  have hInt23 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14745845466917530718158601380803452778422729 : Int) * 6334057574569424671012952508989094006250000 = (14745845466917530718158601380803452778422729 : Int) * 6334057574569424671012952508989094006250000 := rfl
  have hBridge26 : ((q11EdgeS002G026082P05U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082P05AtanArgument_exact : q11EdgeS002G026082P05U / q11EdgeS002G026082Y = q11EdgeS002G026082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G026082P05U = N3.frac (3811322398312496349277) (2516755366452890802500) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3811322398312496349277 : Int) * 1006702146581156321 * (468686508275000000000 : Int) = (3811322398312496349277 : Int) * 2516755366452890802500 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082P05U / q11EdgeS002G026082Y) = N3.frac (3811322398312496349277) (468686508275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082P05AtanArgument = N3.frac (3811322398312496349277) (468686508275000000000) := rfl
  have hInt10 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3811322398312496349277 : Int) * 468686508275000000000 = (3811322398312496349277 : Int) * 468686508275000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082P05U / q11EdgeS002G026082Y) = q11EdgeS002G026082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082P05LogK : Int := 1
def q11EdgeS002G026082P05LogDown : Rat := ((639922686263 : Rat) / 549755813888)
def q11EdgeS002G026082P05LogUp : Rat := ((1279845372527 : Rat) / 1099511627776)
def q11EdgeS002G026082P05LogY : Rat := ((90166872375 : Rat) / 1189678500151)
theorem q11EdgeS002G026082P05LogK_exact : logRed q11EdgeS002G026082P05LogArgument = q11EdgeS002G026082P05LogK := by
  have hBridge1 : q11EdgeS002G026082P05LogArgument = N3.frac (14745845466917530718158601380803452778422729) (6334057574569424671012952508989094006250000) := rfl
  have hInt2 : (6334057574569424671012952508989094006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2082393351179592763301780984241538637547369 : Int) * 14745845466917530718158601380803452778422729 + (-4847864137060385698050079902080403270941255 : Int) * 6334057574569424671012952508989094006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082P05LogArgument.num = (14745845466917530718158601380803452778422729 : Int) ∧ q11EdgeS002G026082P05LogArgument.den = (6334057574569424671012952508989094006250000 : Nat) := N3.canonical hInt2 (2082393351179592763301780984241538637547369) (-4847864137060385698050079902080403270941255) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14745845466917530718158601380803452778422729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14745845466917530718158601380803452778422729 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14745845466917530718158601380803452778422729 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6334057574569424671012952508989094006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6334057574569424671012952508989094006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6334057574569424671012952508989094006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12668115149138849342025905017978188012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14745845466917530718158601380803452778422729 : Int) * 1 * (12668115149138849342025905017978188012500000 : Int) = (14745845466917530718158601380803452778422729 : Int) * 6334057574569424671012952508989094006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082P05LogArgument / pow2z (1 : Int)) = N3.frac (14745845466917530718158601380803452778422729) (12668115149138849342025905017978188012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12668115149138849342025905017978188012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12668115149138849342025905017978188012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14745845466917530718158601380803452778422729 : Int) * 3 ≤ (4 : Int) * 12668115149138849342025905017978188012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6434924195802805213627815929502393714731813 rfl
  have hBridge42 : (q11EdgeS002G026082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12668115149138849342025905017978188012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12668115149138849342025905017978188012499999 rfl
  have hInt45 : (2 : Int) * 12668115149138849342025905017978188012500000 ≤ (14745845466917530718158601380803452778422729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18901306102474893470423994106453982310268187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G026082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G026082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14745845466917530718158601380803452778422729 : Int) - (Nat.log2 6334057574569424671012952508989094006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G026082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G026082P05LogDown_exact : rdn (q11EdgeS002G026082P05LogArgument / pow2z q11EdgeS002G026082P05LogK) = q11EdgeS002G026082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P05LogArgument = N3.frac (14745845466917530718158601380803452778422729) (6334057574569424671012952508989094006250000) := rfl
  have hInt10 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12668115149138849342025905017978188012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14745845466917530718158601380803452778422729 : Int) * 1 * (12668115149138849342025905017978188012500000 : Int) = (14745845466917530718158601380803452778422729 : Int) * 6334057574569424671012952508989094006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P05LogArgument / pow2z q11EdgeS002G026082P05LogK) = N3.frac (14745845466917530718158601380803452778422729) (12668115149138849342025905017978188012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12668115149138849342025905017978188012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1279845372526 : Int) * 12668115149138849342025905017978188012500000 ≤ (14745845466917530718158601380803452778422729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11970272828911690266138838924194568051120704 rfl
  have hInt18 : (14745845466917530718158601380803452778422729 : Int) * 1099511627776 < ((1279845372526 : Int)+1) * 12668115149138849342025905017978188012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697842320227159075887066093783619961379295 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082P05LogArgument / pow2z q11EdgeS002G026082P05LogK)) = N3.frac (1279845372526) 1099511627776 := root129_rdn_cert (1279845372526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P05LogDown = N3.frac (639922686263) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279845372526 : Int) * 549755813888 = (639922686263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082P05LogArgument / pow2z q11EdgeS002G026082P05LogK)) = q11EdgeS002G026082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P05LogUp_exact : rup (q11EdgeS002G026082P05LogArgument / pow2z q11EdgeS002G026082P05LogK) = q11EdgeS002G026082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P05LogArgument = N3.frac (14745845466917530718158601380803452778422729) (6334057574569424671012952508989094006250000) := rfl
  have hInt10 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12668115149138849342025905017978188012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14745845466917530718158601380803452778422729 : Int) * 1 * (12668115149138849342025905017978188012500000 : Int) = (14745845466917530718158601380803452778422729 : Int) * 6334057574569424671012952508989094006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P05LogArgument / pow2z q11EdgeS002G026082P05LogK) = N3.frac (14745845466917530718158601380803452778422729) (12668115149138849342025905017978188012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12668115149138849342025905017978188012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1279845372527 : Int)-1) * 12668115149138849342025905017978188012500000 < (14745845466917530718158601380803452778422729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11970272828911690266138838924194568051120703 rfl
  have hInt18 : (14745845466917530718158601380803452778422729 : Int) * 1099511627776 ≤ (1279845372527 : Int) * 12668115149138849342025905017978188012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 697842320227159075887066093783619961379296 rfl
  have hBridge19 : (rup (q11EdgeS002G026082P05LogArgument / pow2z q11EdgeS002G026082P05LogK)) = N3.frac (1279845372527) 1099511627776 := root129_rup_cert (1279845372527 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P05LogUp = N3.frac (1279845372527) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279845372527 : Int) * 1099511627776 = (1279845372527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082P05LogArgument / pow2z q11EdgeS002G026082P05LogK)) = q11EdgeS002G026082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P05LogY_exact : logCoordinate q11EdgeS002G026082P05LogDown = q11EdgeS002G026082P05LogY := by
  have hBridge1 : q11EdgeS002G026082P05LogDown = N3.frac (639922686263) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((639922686263 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (90166872375 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082P05LogDown - (1 : Rat)) = N3.frac (90166872375) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((639922686263 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1189678500151 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082P05LogDown + (1 : Rat)) = N3.frac (1189678500151) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90166872375 : Int) * 549755813888 * (1189678500151 : Int) = (90166872375 : Int) * 549755813888 * (1189678500151 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082P05LogDown - (1 : Rat)) / (q11EdgeS002G026082P05LogDown + (1 : Rat))) = N3.frac (90166872375) (1189678500151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082P05LogDown = ((q11EdgeS002G026082P05LogDown - (1 : Rat)) / (q11EdgeS002G026082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082P05LogDown = N3.frac (90166872375) (1189678500151) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt23 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90166872375 : Int) * 1189678500151 = (90166872375 : Int) * 1189678500151 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082P05LogDown = q11EdgeS002G026082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082P05LogH0 : Rat := ((438147664927200290077239511529157055309457309240197029033286613004420473235812896073082908642227126787932960825090428687452 : Rat) / 437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077)
def q11EdgeS002G026082P05LogH1 : Rat := ((310047352261259561505065178187629679393544855785443840975662634058873214853489496935179649260402477 : Rat) / 926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431)
def q11EdgeS002G026082P05LogH2 : Rat := ((219207119717043703753066877324474846858703135894603038432506445742905478752 : Rat) / 1091536865363559801650200899100424718485282706503249265115176661539546534385)
def q11EdgeS002G026082P05LogH3 : Rat := ((22133812172184842353440739127432078016430521929111 : Rat) / 154244319045165267900322287217920879432166109191277)
def q11EdgeS002G026082P05LogH4 : Rat := ((15641854854801867820516436 : Rat) / 140118158438431757795257299)
def q11EdgeS002G026082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P05LogP1 : Rat := ((8130064873889538140625 : Rat) / 1415334933721532907022801)
def q11EdgeS002G026082P05LogP2 : Rat := ((66097954853652511710369371634876582275390625 : Rat) / 2003172974612535946757432301531439992625533885601)
def q11EdgeS002G026082P05LogP3 : Rat := ((537380660991616793064328427440495692623485464064621433258056640625 : Rat) / 2835160689255999484805716621040064203857877159748699389909549770232588401)
def q11EdgeS002G026082P05LogP4 : Rat := ((4368939635835485630755522848084271433665753152462499304484998842774591505527496337890625 : Rat) / 4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201)
def q11EdgeS002G026082P05LogP5 : Rat := ((35519762669449832173665687264335023634877876482335216132162144218439297849820270156141557730734348297119140625 : Rat) / 5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001)
def q11EdgeS002G026082P05LogP6 : Rat := ((288777974807786974431288329876654518897024721035101040831999258066854392360691794608576387327274257273044218891300261020660400390625 : Rat) / 8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801)
theorem q11EdgeS002G026082P05LogH6_exact : hsum (q11EdgeS002G026082P05LogY ^ 2) 6 0 = q11EdgeS002G026082P05LogH6 := by
  have hBridge1 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt2 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge6 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge8 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082P05LogH5_exact : hsum (q11EdgeS002G026082P05LogY ^ 2) 5 1 = q11EdgeS002G026082P05LogH5 := by
  have hBridge1 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt2 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge6 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge8 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8130064873889538140625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1415334933721532907022801 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH6)) = q11EdgeS002G026082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 5 0 q11EdgeS002G026082P05LogH6 q11EdgeS002G026082P05LogH5 q11EdgeS002G026082P05LogH6_exact hBridge32
theorem q11EdgeS002G026082P05LogH4_exact : hsum (q11EdgeS002G026082P05LogY ^ 2) 4 2 = q11EdgeS002G026082P05LogH4 := by
  have hBridge1 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt2 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge6 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge8 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P05LogH4 = N3.frac (15641854854801867820516436) (140118158438431757795257299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15568684270936861977250811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8130064873889538140625 : Int) * (1 : Int) * (15568684270936861977250811 : Int) = (8130064873889538140625 : Int) * 1415334933721532907022801 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH5) = N3.frac (8130064873889538140625) (15568684270936861977250811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15568684270936861977250811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140118158438431757795257299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15568684270936861977250811 + (8130064873889538140625 : Int) * 9) * (140118158438431757795257299 : Int) = (15641854854801867820516436 : Int) * 9 * 15568684270936861977250811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH5)) = N3.frac (15641854854801867820516436) (140118158438431757795257299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140118158438431757795257299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140118158438431757795257299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15641854854801867820516436 : Int) * 140118158438431757795257299 = (15641854854801867820516436 : Int) * 140118158438431757795257299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH5)) = q11EdgeS002G026082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 4 1 q11EdgeS002G026082P05LogH5 q11EdgeS002G026082P05LogH4 q11EdgeS002G026082P05LogH5_exact hBridge32
theorem q11EdgeS002G026082P05LogH3_exact : hsum (q11EdgeS002G026082P05LogY ^ 2) 3 3 = q11EdgeS002G026082P05LogH3 := by
  have hBridge1 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt2 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge6 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge8 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P05LogH3 = N3.frac (22133812172184842353440739127432078016430521929111) (154244319045165267900322287217920879432166109191277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P05LogH4 = N3.frac (15641854854801867820516436) (140118158438431757795257299) := rfl
  have hInt19 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140118158438431757795257299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22034902720737895414331755316845839918880872741611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8130064873889538140625 : Int) * (15641854854801867820516436 : Int) * (22034902720737895414331755316845839918880872741611 : Int) = (14129921635278134158426258655176871078521312500 : Int) * 1415334933721532907022801 * 140118158438431757795257299 := rfl
  have hBridge23 : ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH4) = N3.frac (14129921635278134158426258655176871078521312500) (22034902720737895414331755316845839918880872741611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22034902720737895414331755316845839918880872741611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154244319045165267900322287217920879432166109191277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22034902720737895414331755316845839918880872741611 + (14129921635278134158426258655176871078521312500 : Int) * 7) * (154244319045165267900322287217920879432166109191277 : Int) = (22133812172184842353440739127432078016430521929111 : Int) * 7 * 22034902720737895414331755316845839918880872741611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH4)) = N3.frac (22133812172184842353440739127432078016430521929111) (154244319045165267900322287217920879432166109191277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154244319045165267900322287217920879432166109191277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154244319045165267900322287217920879432166109191277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22133812172184842353440739127432078016430521929111 : Int) * 154244319045165267900322287217920879432166109191277 = (22133812172184842353440739127432078016430521929111 : Int) * 154244319045165267900322287217920879432166109191277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH4)) = q11EdgeS002G026082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 3 2 q11EdgeS002G026082P05LogH4 q11EdgeS002G026082P05LogH3 q11EdgeS002G026082P05LogH4_exact hBridge32
theorem q11EdgeS002G026082P05LogH2_exact : hsum (q11EdgeS002G026082P05LogY ^ 2) 2 4 = q11EdgeS002G026082P05LogH2 := by
  have hBridge1 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt2 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge6 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge8 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P05LogH2 = N3.frac (219207119717043703753066877324474846858703135894603038432506445742905478752) (1091536865363559801650200899100424718485282706503249265115176661539546534385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P05LogH3 = N3.frac (22133812172184842353440739127432078016430521929111) (154244319045165267900322287217920879432166109191277) := rfl
  have hInt19 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (154244319045165267900322287217920879432166109191277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218307373072711960330040179820084943697056541300649853023035332307909306877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8130064873889538140625 : Int) * (22133812172184842353440739127432078016430521929111 : Int) * (218307373072711960330040179820084943697056541300649853023035332307909306877 : Int) = (179949328866348684605339500877980632329318918790637081894222686999234375 : Int) * 1415334933721532907022801 * 154244319045165267900322287217920879432166109191277 := rfl
  have hBridge23 : ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH3) = N3.frac (179949328866348684605339500877980632329318918790637081894222686999234375) (218307373072711960330040179820084943697056541300649853023035332307909306877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (218307373072711960330040179820084943697056541300649853023035332307909306877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1091536865363559801650200899100424718485282706503249265115176661539546534385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 218307373072711960330040179820084943697056541300649853023035332307909306877 + (179949328866348684605339500877980632329318918790637081894222686999234375 : Int) * 5) * (1091536865363559801650200899100424718485282706503249265115176661539546534385 : Int) = (219207119717043703753066877324474846858703135894603038432506445742905478752 : Int) * 5 * 218307373072711960330040179820084943697056541300649853023035332307909306877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH3)) = N3.frac (219207119717043703753066877324474846858703135894603038432506445742905478752) (1091536865363559801650200899100424718485282706503249265115176661539546534385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1091536865363559801650200899100424718485282706503249265115176661539546534385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1091536865363559801650200899100424718485282706503249265115176661539546534385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219207119717043703753066877324474846858703135894603038432506445742905478752 : Int) * 1091536865363559801650200899100424718485282706503249265115176661539546534385 = (219207119717043703753066877324474846858703135894603038432506445742905478752 : Int) * 1091536865363559801650200899100424718485282706503249265115176661539546534385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH3)) = q11EdgeS002G026082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 2 3 q11EdgeS002G026082P05LogH3 q11EdgeS002G026082P05LogH2 q11EdgeS002G026082P05LogH3_exact hBridge32
theorem q11EdgeS002G026082P05LogH1_exact : hsum (q11EdgeS002G026082P05LogY ^ 2) 1 5 = q11EdgeS002G026082P05LogH1 := by
  have hBridge1 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt2 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge6 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge8 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P05LogH1 = N3.frac (310047352261259561505065178187629679393544855785443840975662634058873214853489496935179649260402477) (926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P05LogH2 = N3.frac (219207119717043703753066877324474846858703135894603038432506445742905478752) (1091536865363559801650200899100424718485282706503249265115176661539546534385) := rfl
  have hInt19 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1091536865363559801650200899100424718485282706503249265115176661539546534385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (308978051398788740019681085317001351621656164731713282974077595147677092801450284136269541545102477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8130064873889538140625 : Int) * (219207119717043703753066877324474846858703135894603038432506445742905478752 : Int) * (308978051398788740019681085317001351621656164731713282974077595147677092801450284136269541545102477 : Int) = (356433620823607161794697623542775923962897017910186000528346303732040684013070932970035905100000 : Int) * 1415334933721532907022801 * 1091536865363559801650200899100424718485282706503249265115176661539546534385 := rfl
  have hBridge23 : ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH2) = N3.frac (356433620823607161794697623542775923962897017910186000528346303732040684013070932970035905100000) (308978051398788740019681085317001351621656164731713282974077595147677092801450284136269541545102477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308978051398788740019681085317001351621656164731713282974077595147677092801450284136269541545102477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 308978051398788740019681085317001351621656164731713282974077595147677092801450284136269541545102477 + (356433620823607161794697623542775923962897017910186000528346303732040684013070932970035905100000 : Int) * 3) * (926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431 : Int) = (310047352261259561505065178187629679393544855785443840975662634058873214853489496935179649260402477 : Int) * 3 * 308978051398788740019681085317001351621656164731713282974077595147677092801450284136269541545102477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH2)) = N3.frac (310047352261259561505065178187629679393544855785443840975662634058873214853489496935179649260402477) (926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310047352261259561505065178187629679393544855785443840975662634058873214853489496935179649260402477 : Int) * 926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431 = (310047352261259561505065178187629679393544855785443840975662634058873214853489496935179649260402477 : Int) * 926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH2)) = q11EdgeS002G026082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 1 4 q11EdgeS002G026082P05LogH2 q11EdgeS002G026082P05LogH1 q11EdgeS002G026082P05LogH2_exact hBridge32
theorem q11EdgeS002G026082P05LogH0_exact : hsum (q11EdgeS002G026082P05LogY ^ 2) 0 6 = q11EdgeS002G026082P05LogH0 := by
  have hBridge1 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt2 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge6 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge8 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P05LogH0 = N3.frac (438147664927200290077239511529157055309457309240197029033286613004420473235812896073082908642227126787932960825090428687452) (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P05LogH1 = N3.frac (310047352261259561505065178187629679393544855785443840975662634058873214853489496935179649260402477) (926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431) := rfl
  have hInt19 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8130064873889538140625 : Int) * (310047352261259561505065178187629679393544855785443840975662634058873214853489496935179649260402477 : Int) * (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 : Int) = (840235029287240808321299545440150788231389795784962188291116772434182554472985558943511467764381649817776165609908109375 : Int) * 1415334933721532907022801 * 926934154196366220059043255951004054864968494195139848922232785443031278404350852408808624635307431 := rfl
  have hBridge23 : ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH1) = N3.frac (840235029287240808321299545440150788231389795784962188291116772434182554472985558943511467764381649817776165609908109375) (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 + (840235029287240808321299545440150788231389795784962188291116772434182554472985558943511467764381649817776165609908109375 : Int) * 1) * (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 : Int) = (438147664927200290077239511529157055309457309240197029033286613004420473235812896073082908642227126787932960825090428687452 : Int) * 1 * 437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH1)) = N3.frac (438147664927200290077239511529157055309457309240197029033286613004420473235812896073082908642227126787932960825090428687452) (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (438147664927200290077239511529157055309457309240197029033286613004420473235812896073082908642227126787932960825090428687452 : Int) * 437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 = (438147664927200290077239511529157055309457309240197029033286613004420473235812896073082908642227126787932960825090428687452 : Int) * 437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P05LogY ^ 2) * q11EdgeS002G026082P05LogH1)) = q11EdgeS002G026082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 0 5 q11EdgeS002G026082P05LogH1 q11EdgeS002G026082P05LogH0 q11EdgeS002G026082P05LogH1_exact hBridge32
theorem q11EdgeS002G026082P05LogP0_exact : (q11EdgeS002G026082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P05LogP0 := by
  have hBridge1 : q11EdgeS002G026082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082P05LogP1_exact : (q11EdgeS002G026082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P05LogP1 := by
  have hBridge1 : q11EdgeS002G026082P05LogP1 = N3.frac (8130064873889538140625) (1415334933721532907022801) := rfl
  have hBridge2 : q11EdgeS002G026082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt4 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge8 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge10 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8130064873889538140625 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1 * 1415334933721532907022801 := rfl
  have hBridge15 : (q11EdgeS002G026082P05LogP0 * (q11EdgeS002G026082P05LogY ^ 2)) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8130064873889538140625 : Int) * 1415334933721532907022801 = (8130064873889538140625 : Int) * 1415334933721532907022801 := rfl
  have hBridge19 : (q11EdgeS002G026082P05LogP0 * (q11EdgeS002G026082P05LogY ^ 2)) = q11EdgeS002G026082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 0 q11EdgeS002G026082P05LogP0 q11EdgeS002G026082P05LogP1 q11EdgeS002G026082P05LogP0_exact hBridge19
theorem q11EdgeS002G026082P05LogP2_exact : (q11EdgeS002G026082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P05LogP2 := by
  have hBridge1 : q11EdgeS002G026082P05LogP2 = N3.frac (66097954853652511710369371634876582275390625) (2003172974612535946757432301531439992625533885601) := rfl
  have hBridge2 : q11EdgeS002G026082P05LogP1 = N3.frac (8130064873889538140625) (1415334933721532907022801) := rfl
  have hBridge3 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt4 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge8 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge10 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge9.trans hBridge8
  have hInt11 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2003172974612535946757432301531439992625533885601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8130064873889538140625 : Int) * (8130064873889538140625 : Int) * (2003172974612535946757432301531439992625533885601 : Int) = (66097954853652511710369371634876582275390625 : Int) * 1415334933721532907022801 * 1415334933721532907022801 := rfl
  have hBridge15 : (q11EdgeS002G026082P05LogP1 * (q11EdgeS002G026082P05LogY ^ 2)) = N3.frac (66097954853652511710369371634876582275390625) (2003172974612535946757432301531439992625533885601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2003172974612535946757432301531439992625533885601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2003172974612535946757432301531439992625533885601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66097954853652511710369371634876582275390625 : Int) * 2003172974612535946757432301531439992625533885601 = (66097954853652511710369371634876582275390625 : Int) * 2003172974612535946757432301531439992625533885601 := rfl
  have hBridge19 : (q11EdgeS002G026082P05LogP1 * (q11EdgeS002G026082P05LogY ^ 2)) = q11EdgeS002G026082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 1 q11EdgeS002G026082P05LogP1 q11EdgeS002G026082P05LogP2 q11EdgeS002G026082P05LogP1_exact hBridge19
theorem q11EdgeS002G026082P05LogP3_exact : (q11EdgeS002G026082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P05LogP3 := by
  have hBridge1 : q11EdgeS002G026082P05LogP3 = N3.frac (537380660991616793064328427440495692623485464064621433258056640625) (2835160689255999484805716621040064203857877159748699389909549770232588401) := rfl
  have hBridge2 : q11EdgeS002G026082P05LogP2 = N3.frac (66097954853652511710369371634876582275390625) (2003172974612535946757432301531439992625533885601) := rfl
  have hBridge3 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt4 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge8 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge10 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge9.trans hBridge8
  have hInt11 : (2003172974612535946757432301531439992625533885601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2835160689255999484805716621040064203857877159748699389909549770232588401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66097954853652511710369371634876582275390625 : Int) * (8130064873889538140625 : Int) * (2835160689255999484805716621040064203857877159748699389909549770232588401 : Int) = (537380660991616793064328427440495692623485464064621433258056640625 : Int) * 2003172974612535946757432301531439992625533885601 * 1415334933721532907022801 := rfl
  have hBridge15 : (q11EdgeS002G026082P05LogP2 * (q11EdgeS002G026082P05LogY ^ 2)) = N3.frac (537380660991616793064328427440495692623485464064621433258056640625) (2835160689255999484805716621040064203857877159748699389909549770232588401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2835160689255999484805716621040064203857877159748699389909549770232588401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2835160689255999484805716621040064203857877159748699389909549770232588401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (537380660991616793064328427440495692623485464064621433258056640625 : Int) * 2835160689255999484805716621040064203857877159748699389909549770232588401 = (537380660991616793064328427440495692623485464064621433258056640625 : Int) * 2835160689255999484805716621040064203857877159748699389909549770232588401 := rfl
  have hBridge19 : (q11EdgeS002G026082P05LogP2 * (q11EdgeS002G026082P05LogY ^ 2)) = q11EdgeS002G026082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 2 q11EdgeS002G026082P05LogP2 q11EdgeS002G026082P05LogP3 q11EdgeS002G026082P05LogP2_exact hBridge19
theorem q11EdgeS002G026082P05LogP4_exact : (q11EdgeS002G026082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P05LogP4 := by
  have hBridge1 : q11EdgeS002G026082P05LogP4 = N3.frac (4368939635835485630755522848084271433665753152462499304484998842774591505527496337890625) (4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201) := rfl
  have hBridge2 : q11EdgeS002G026082P05LogP3 = N3.frac (537380660991616793064328427440495692623485464064621433258056640625) (2835160689255999484805716621040064203857877159748699389909549770232588401) := rfl
  have hBridge3 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt4 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge8 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge10 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge9.trans hBridge8
  have hInt11 : (2835160689255999484805716621040064203857877159748699389909549770232588401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (537380660991616793064328427440495692623485464064621433258056640625 : Int) * (8130064873889538140625 : Int) * (4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201 : Int) = (4368939635835485630755522848084271433665753152462499304484998842774591505527496337890625 : Int) * 2835160689255999484805716621040064203857877159748699389909549770232588401 * 1415334933721532907022801 := rfl
  have hBridge15 : (q11EdgeS002G026082P05LogP3 * (q11EdgeS002G026082P05LogY ^ 2)) = N3.frac (4368939635835485630755522848084271433665753152462499304484998842774591505527496337890625) (4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4368939635835485630755522848084271433665753152462499304484998842774591505527496337890625 : Int) * 4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201 = (4368939635835485630755522848084271433665753152462499304484998842774591505527496337890625 : Int) * 4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201 := rfl
  have hBridge19 : (q11EdgeS002G026082P05LogP3 * (q11EdgeS002G026082P05LogY ^ 2)) = q11EdgeS002G026082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 3 q11EdgeS002G026082P05LogP3 q11EdgeS002G026082P05LogP4 q11EdgeS002G026082P05LogP3_exact hBridge19
theorem q11EdgeS002G026082P05LogP5_exact : (q11EdgeS002G026082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P05LogP5 := by
  have hBridge1 : q11EdgeS002G026082P05LogP5 = N3.frac (35519762669449832173665687264335023634877876482335216132162144218439297849820270156141557730734348297119140625) (5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001) := rfl
  have hBridge2 : q11EdgeS002G026082P05LogP4 = N3.frac (4368939635835485630755522848084271433665753152462499304484998842774591505527496337890625) (4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201) := rfl
  have hBridge3 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt4 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge8 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge10 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge9.trans hBridge8
  have hInt11 : (4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4368939635835485630755522848084271433665753152462499304484998842774591505527496337890625 : Int) * (8130064873889538140625 : Int) * (5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001 : Int) = (35519762669449832173665687264335023634877876482335216132162144218439297849820270156141557730734348297119140625 : Int) * 4012701966218035584671182926194822748333196944567704973689319417502299906512341352419084955131201 * 1415334933721532907022801 := rfl
  have hBridge15 : (q11EdgeS002G026082P05LogP4 * (q11EdgeS002G026082P05LogY ^ 2)) = N3.frac (35519762669449832173665687264335023634877876482335216132162144218439297849820270156141557730734348297119140625) (5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35519762669449832173665687264335023634877876482335216132162144218439297849820270156141557730734348297119140625 : Int) * 5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001 = (35519762669449832173665687264335023634877876482335216132162144218439297849820270156141557730734348297119140625 : Int) * 5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001 := rfl
  have hBridge19 : (q11EdgeS002G026082P05LogP4 * (q11EdgeS002G026082P05LogY ^ 2)) = q11EdgeS002G026082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 4 q11EdgeS002G026082P05LogP4 q11EdgeS002G026082P05LogP5 q11EdgeS002G026082P05LogP4_exact hBridge19
theorem q11EdgeS002G026082P05LogP6_exact : (q11EdgeS002G026082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P05LogP6 := by
  have hBridge1 : q11EdgeS002G026082P05LogP6 = N3.frac (288777974807786974431288329876654518897024721035101040831999258066854392360691794608576387327274257273044218891300261020660400390625) (8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801) := rfl
  have hBridge2 : q11EdgeS002G026082P05LogP5 = N3.frac (35519762669449832173665687264335023634877876482335216132162144218439297849820270156141557730734348297119140625) (5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001) := rfl
  have hBridge3 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hInt4 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge8 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge10 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge9.trans hBridge8
  have hInt11 : (5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35519762669449832173665687264335023634877876482335216132162144218439297849820270156141557730734348297119140625 : Int) * (8130064873889538140625 : Int) * (8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801 : Int) = (288777974807786974431288329876654518897024721035101040831999258066854392360691794608576387327274257273044218891300261020660400390625 : Int) * 5679317271401468172323613142645674084691245707070286582402538912103718060796622214469342820447568118676820579993253514001 * 1415334933721532907022801 := rfl
  have hBridge15 : (q11EdgeS002G026082P05LogP5 * (q11EdgeS002G026082P05LogY ^ 2)) = N3.frac (288777974807786974431288329876654518897024721035101040831999258066854392360691794608576387327274257273044218891300261020660400390625) (8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (288777974807786974431288329876654518897024721035101040831999258066854392360691794608576387327274257273044218891300261020660400390625 : Int) * 8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801 = (288777974807786974431288329876654518897024721035101040831999258066854392360691794608576387327274257273044218891300261020660400390625 : Int) * 8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801 := rfl
  have hBridge19 : (q11EdgeS002G026082P05LogP5 * (q11EdgeS002G026082P05LogY ^ 2)) = q11EdgeS002G026082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05LogY ^ 2) 5 q11EdgeS002G026082P05LogP5 q11EdgeS002G026082P05LogP6 q11EdgeS002G026082P05LogP5_exact hBridge19
def q11EdgeS002G026082P05LogPositive : QI := ⟨((232277422937 : Rat) / 274877906944), ((464554845875 : Rat) / 549755813888)⟩
theorem q11EdgeS002G026082P05LogPositive_exact : logPos q11EdgeS002G026082P05LogArgument q11EdgeS002G026082P05LogK = q11EdgeS002G026082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082P05LogArgument q11EdgeS002G026082P05LogK q11EdgeS002G026082P05LogDown q11EdgeS002G026082P05LogUp q11EdgeS002G026082P05LogY q11EdgeS002G026082P05LogH0 q11EdgeS002G026082P05LogP6 q11EdgeS002G026082P05LogPositive
    q11EdgeS002G026082P05LogDown_exact q11EdgeS002G026082P05LogUp_exact q11EdgeS002G026082P05LogY_exact q11EdgeS002G026082P05LogH0_exact q11EdgeS002G026082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P05LogDown = N3.frac (639922686263) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G026082P05LogUp = N3.frac (1279845372527) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082P05LogY = N3.frac (90166872375) (1189678500151) := rfl
  have hBridge7 : q11EdgeS002G026082P05LogH0 = N3.frac (438147664927200290077239511529157055309457309240197029033286613004420473235812896073082908642227126787932960825090428687452) (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077) := rfl
  have hBridge8 : q11EdgeS002G026082P05LogP6 = N3.frac (288777974807786974431288329876654518897024721035101040831999258066854392360691794608576387327274257273044218891300261020660400390625) (8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (639922686263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639922686262 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1189678500151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189678500150 rfl
  have hInt15 : (0 : Int) * 1189678500151 ≤ (90166872375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90166872375 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G026082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90166872375 : Int) * (438147664927200290077239511529157055309457309240197029033286613004420473235812896073082908642227126787932960825090428687452 : Int) * (520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627 : Int) = (39506404584895132221457433928356845297418653332771753736698523661565596121090644679600805296337477876850494968771803381295523247938500 : Int) * 1189678500151 * 437307429897913049268918211983716904521225919444412066844995496231986290681339910514139397174462745138115184659480520578077 := rfl
  have hBridge21 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogH0) = N3.frac (39506404584895132221457433928356845297418653332771753736698523661565596121090644679600805296337477876850494968771803381295523247938500) (520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (39506404584895132221457433928356845297418653332771753736698523661565596121090644679600805296337477876850494968771803381295523247938500 : Int) * (520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627 : Int) = (79012809169790264442914867856713690594837306665543507473397047323131192242181289359201610592674955753700989937543606762591046495877000 : Int) * 1 * 520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogH0)) = N3.frac (79012809169790264442914867856713690594837306665543507473397047323131192242181289359201610592674955753700989937543606762591046495877000) (520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9562797739790748231379460124032442346044158108862677129338939179123298501929688506573949493320117645478449480274329811167442065859937739793863326354718756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90166872375 : Int) * (288777974807786974431288329876654518897024721035101040831999258066854392360691794608576387327274257273044218891300261020660400390625 : Int) * (9562797739790748231379460124032442346044158108862677129338939179123298501929688506573949493320117645478449480274329811167442065859937739793863326354718756951 : Int) = (26038206799204693279733363046815207497355053788791933443928540918208749213694672011181220196576905312161493612503434633254073560237884521484375 : Int) * 1189678500151 * 8038136133902554072516376869114192984750010165070164413674235814683117240424650696192145389023256023989622255636204949964528331322532904279736801 := rfl
  have hBridge31 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) = N3.frac (26038206799204693279733363046815207497355053788791933443928540918208749213694672011181220196576905312161493612503434633254073560237884521484375) (9562797739790748231379460124032442346044158108862677129338939179123298501929688506573949493320117645478449480274329811167442065859937739793863326354718756951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1189678500151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (90166872375 : Int) * (90166872375 : Int) * (1415334933721532907022801 : Int) = (8130064873889538140625 : Int) * 1189678500151 * 1189678500151 := rfl
  have hBridge36 : (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) = N3.frac (8130064873889538140625) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G026082P05LogY ^ 2) = (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogY) := pow_two q11EdgeS002G026082P05LogY
  have hBridge38 : (q11EdgeS002G026082P05LogY ^ 2) = N3.frac (8130064873889538140625) (1415334933721532907022801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1415334933721532907022801 - (8130064873889538140625 : Int) * 1) * (1415334933721532907022801 : Int) = (1407204868847643368882176 : Int) * 1 * 1415334933721532907022801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2)) = N3.frac (1407204868847643368882176) (1415334933721532907022801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9562797739790748231379460124032442346044158108862677129338939179123298501929688506573949493320117645478449480274329811167442065859937739793863326354718756951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1415334933721532907022801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9507866455224801394506193252430109059619195100539241508668484825181424319359897467361259229496406839138396469390967633517831356970914124550099087952053272576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1407204868847643368882176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (26038206799204693279733363046815207497355053788791933443928540918208749213694672011181220196576905312161493612503434633254073560237884521484375 : Int) * 1415334933721532907022801 * (9507866455224801394506193252430109059619195100539241508668484825181424319359897467361259229496406839138396469390967633517831356970914124550099087952053272576 : Int) = (26038206799204693279733363046815207497355053788791933443928540918208749213694672011181220196576905312161493612503434633254073560237884521484375 : Int) * 9562797739790748231379460124032442346044158108862677129338939179123298501929688506573949493320117645478449480274329811167442065859937739793863326354718756951 * (1407204868847643368882176 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) / ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2))) = N3.frac (26038206799204693279733363046815207497355053788791933443928540918208749213694672011181220196576905312161493612503434633254073560237884521484375) (9507866455224801394506193252430109059619195100539241508668484825181424319359897467361259229496406839138396469390967633517831356970914124550099087952053272576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9507866455224801394506193252430109059619195100539241508668484825181424319359897467361259229496406839138396469390967633517831356970914124550099087952053272576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4753933227612400697253096626215054529809597550269620754334242412590712159679948733680629614748203419569198234695483816758915678485457062275049543976026636288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (26038206799204693279733363046815207497355053788791933443928540918208749213694672011181220196576905312161493612503434633254073560237884521484375 : Int) * (4753933227612400697253096626215054529809597550269620754334242412590712159679948733680629614748203419569198234695483816758915678485457062275049543976026636288 : Int) = (26038206799204693279733363046815207497355053788791933443928540918208749213694672011181220196576905312161493612503434633254073560237884521484375 : Int) * 1 * 9507866455224801394506193252430109059619195100539241508668484825181424319359897467361259229496406839138396469390967633517831356970914124550099087952053272576 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) / ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2)))) = N3.frac (26038206799204693279733363046815207497355053788791933443928540918208749213694672011181220196576905312161493612503434633254073560237884521484375) (4753933227612400697253096626215054529809597550269620754334242412590712159679948733680629614748203419569198234695483816758915678485457062275049543976026636288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G026082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G026082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G026082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G026082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1279845372527 : Int) * 549755813888 - (639922686263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G026082P05LogUp - q11EdgeS002G026082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1279845372526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (639922686263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1279845372526 : Int) = (1 : Int) * 1099511627776 * (639922686263 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G026082P05LogUp - q11EdgeS002G026082P05LogDown) / q11EdgeS002G026082P05LogDown) = N3.frac (1) (1279845372526) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4753933227612400697253096626215054529809597550269620754334242412590712159679948733680629614748203419569198234695483816758915678485457062275049543976026636288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((79012809169790264442914867856713690594837306665543507473397047323131192242181289359201610592674955753700989937543606762591046495877000 : Int) * 4753933227612400697253096626215054529809597550269620754334242412590712159679948733680629614748203419569198234695483816758915678485457062275049543976026636288 - (26038206799204693279733363046815207497355053788791933443928540918208749213694672011181220196576905312161493612503434633254073560237884521484375 : Int) * 520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627) * (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 : Int) = (7941943554646755180625395727353646542994590331406368118021183971603726469544697349625342890458398363280348918831000990796429455395118221408072913790462839875 : Int) * 520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627 * 4753933227612400697253096626215054529809597550269620754334242412590712159679948733680629614748203419569198234695483816758915678485457062275049543976026636288 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) / ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2))))) = N3.frac (7941943554646755180625395727353646542994590331406368118021183971603726469544697349625342890458398363280348918831000990796429455395118221408072913790462839875) (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G026082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7941943554646755180625395727353646542994590331406368118021183971603726469544697349625342890458398363280348918831000990796429455395118221408072913790462839875 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168) * (24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000 : Int) = (21070896673600337196913530964676001514586012899593835207520300860516603851832163360133048042537741825491752708408134165954685973080811814745868129064271545109420949169014303 : Int) * 52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) / ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2))))) + ((q11EdgeS002G026082P05LogK : Rat) * L2.lo)) = N3.frac (21070896673600337196913530964676001514586012899593835207520300860516603851832163360133048042537741825491752708408134165954685973080811814745868129064271545109420949169014303) (24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4753933227612400697253096626215054529809597550269620754334242412590712159679948733680629614748203419569198234695483816758915678485457062275049543976026636288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((79012809169790264442914867856713690594837306665543507473397047323131192242181289359201610592674955753700989937543606762591046495877000 : Int) * 4753933227612400697253096626215054529809597550269620754334242412590712159679948733680629614748203419569198234695483816758915678485457062275049543976026636288 + (26038206799204693279733363046815207497355053788791933443928540918208749213694672011181220196576905312161493612503434633254073560237884521484375 : Int) * 520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627) * (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 : Int) = (7941943554647328021174978230605800676981620265971309929204537394139492897444897942108044173242644350124673610747868543655904530957049811026398147249935496125 : Int) * 520255247305837771499257585495077001404996522588454094902160196557619422249370372623477913309054125915139040228769189384127336851789627 * 4753933227612400697253096626215054529809597550269620754334242412590712159679948733680629614748203419569198234695483816758915678485457062275049543976026636288 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) / ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2))))) = N3.frac (7941943554647328021174978230605800676981620265971309929204537394139492897444897942108044173242644350124673610747868543655904530957049811026398147249935496125) (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1279845372526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7941943554647328021174978230605800676981620265971309929204537394139492897444897942108044173242644350124673610747868543655904530957049811026398147249935496125 : Int) * 1279845372526 + (1 : Int) * 52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168) * (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 : Int) = (7941943554688187070733853025366410180396135094589114841031026730913016250386025388017538308227954912125875176215285928781854556588816801532053224681469916093 : Int) * 52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 * 1279845372526 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) / ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2))))) + ((q11EdgeS002G026082P05LogUp - q11EdgeS002G026082P05LogDown) / q11EdgeS002G026082P05LogDown)) = N3.frac (7941943554688187070733853025366410180396135094589114841031026730913016250386025388017538308227954912125875176215285928781854556588816801532053224681469916093) (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G026082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7941943554688187070733853025366410180396135094589114841031026730913016250386025388017538308227954912125875176215285928781854556588816801532053224681469916093 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168) * (24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000 : Int) = (21070896673620093461676767279219010340398986315956174381236725961015878872974648361187188730254243054261061362786317137718624057576045780671241389254447127948922113120762337 : Int) * 52293265503736407669784062888365599827905573052965828297676666538497833756479436070486925762230237615261180581650321984348072463340027685025544983736292999168 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) / ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2))))) + ((q11EdgeS002G026082P05LogUp - q11EdgeS002G026082P05LogDown) / q11EdgeS002G026082P05LogDown)) + ((q11EdgeS002G026082P05LogK : Rat) * L2.hi)) = N3.frac (21070896673620093461676767279219010340398986315956174381236725961015878872974648361187188730254243054261061362786317137718624057576045780671241389254447127948922113120762337) (24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (929109691748 : Int) * 24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000 ≤ (21070896673600337196913530964676001514586012899593835207520300860516603851832163360133048042537741825491752708408134165954685973080811814745868129064271545109420949169014303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5989024921940914445795862658065657248381894285236631858224790017176541745279108368549765230512628057977991564040657775884943313168188932019151860039607853617870832956080128 rfl
  have hInt114 : (21070896673600337196913530964676001514586012899593835207520300860516603851832163360133048042537741825491752708408134165954685973080811814745868129064271545109420949169014303 : Int) * 1099511627776 < ((929109691748 : Int)+1) * 24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18946347194022262124039830171240754412721150726744296704739013530920035782949382494528793577923878983600864227838196014564233696099631276065691290927176146382129167043919871 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) / ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2))))) + ((q11EdgeS002G026082P05LogK : Rat) * L2.lo))) = N3.frac (929109691748) 1099511627776 := root129_rdn_cert (929109691748 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((929109691750 : Int)-1) * 24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000 < (21070896673620093461676767279219010340398986315956174381236725961015878872974648361187188730254243054261061362786317137718624057576045780671241389254447127948922113120762337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2775895634577329320898945459116093150450186789213100972803255273350462955753920961553560881722840781919284157494413284869891492471640176018243120182280782051004416903872511 rfl
  have hInt118 : (21070896673620093461676767279219010340398986315956174381236725961015878872974648361187188730254243054261061362786317137718624057576045780671241389254447127948922113120762337 : Int) * 1099511627776 ≤ (929109691750 : Int) * 24935372115963176569835692829306411661103045011980928562963803548096577528228490863078558808436507041578855791878853790449177009267820208084843150966784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22159476481385847248936747370190318510652858222767827590160548274746114572474569901524997926713666259659571634384440505579285516796180032066600030784503217948995583096127488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) / ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2))))) + ((q11EdgeS002G026082P05LogUp - q11EdgeS002G026082P05LogDown) / q11EdgeS002G026082P05LogDown)) + ((q11EdgeS002G026082P05LogK : Rat) * L2.hi))) = N3.frac (929109691750) 1099511627776 := root129_rup_cert (929109691750 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G026082P05LogPositive.lo = N3.frac (232277422937) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G026082P05LogPositive.hi = N3.frac (464554845875) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (929109691748 : Int) * 274877906944 = (232277422937 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) / ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2))))) + ((q11EdgeS002G026082P05LogK : Rat) * L2.lo))) = q11EdgeS002G026082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (929109691750 : Int) * 549755813888 = (464554845875 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G026082P05LogY * q11EdgeS002G026082P05LogP6) / ((1 : Rat) - (q11EdgeS002G026082P05LogY ^ 2))))) + ((q11EdgeS002G026082P05LogUp - q11EdgeS002G026082P05LogDown) / q11EdgeS002G026082P05LogDown)) + ((q11EdgeS002G026082P05LogK : Rat) * L2.hi))) = q11EdgeS002G026082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G026082P05LogValue : QI := ⟨((232277422937 : Rat) / 274877906944), ((464554845875 : Rat) / 549755813888)⟩
theorem q11EdgeS002G026082P05LogValue_exact : logI q11EdgeS002G026082P05LogArgument = q11EdgeS002G026082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082P05LogArgument q11EdgeS002G026082P05LogK q11EdgeS002G026082P05LogPositive q11EdgeS002G026082P05LogValue q11EdgeS002G026082P05LogK_exact q11EdgeS002G026082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P05LogArgument = N3.frac (14745845466917530718158601380803452778422729) (6334057574569424671012952508989094006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6334057574569424671012952508989094006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6334057574569424671012952508989094006249999 rfl
  have hInt7 : (0 : Int) * 6334057574569424671012952508989094006250000 < (14745845466917530718158601380803452778422729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14745845466917530718158601380803452778422728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P05LogPositive.lo = N3.frac (232277422937) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G026082P05LogPositive.hi = N3.frac (464554845875) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G026082P05LogValue.lo = N3.frac (232277422937) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G026082P05LogValue.hi = N3.frac (464554845875) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (232277422937 : Int) * 274877906944 = (232277422937 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G026082P05LogPositive.lo = q11EdgeS002G026082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464554845875 : Int) * 549755813888 = (464554845875 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G026082P05LogPositive.hi = q11EdgeS002G026082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082P05AtanMagnitude : Rat := ((3811322398312496349277 : Rat) / 468686508275000000000)
def q11EdgeS002G026082P05AtanReduced : Rat := ((468686508275000000000 : Rat) / 3811322398312496349277)
def q11EdgeS002G026082P05AtanRatio : Rat := ((468686508275000000000 : Rat) / 3811322398312496349277)
def q11EdgeS002G026082P05AtanDown : Rat := ((135209308417 : Rat) / 1099511627776)
def q11EdgeS002G026082P05AtanUp : Rat := ((67604654209 : Rat) / 549755813888)
def q11EdgeS002G026082P05AtanIndex : Nat := 0
theorem q11EdgeS002G026082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082P05AtanArgument = q11EdgeS002G026082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082P05AtanArgument = N3.frac (3811322398312496349277) (468686508275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (468686508275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468686508274999999999 rfl
  have hInt5 : (0 : Int) * 468686508275000000000 ≤ (3811322398312496349277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3811322398312496349277 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082P05AtanMagnitude = N3.frac (3811322398312496349277) (468686508275000000000) := rfl
  have hInt8 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3811322398312496349277 : Int) * 468686508275000000000 = (3811322398312496349277 : Int) * 468686508275000000000 := rfl
  have hBridge11 : q11EdgeS002G026082P05AtanArgument = q11EdgeS002G026082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082P05AtanMagnitude = q11EdgeS002G026082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G026082P05AtanMagnitude = N3.frac (3811322398312496349277) (468686508275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (468686508275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468686508274999999999 rfl
  have hInt5 : (1 : Int) * 468686508275000000000 < (3811322398312496349277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3342635890037496349276 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (468686508275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3811322398312496349277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3811322398312496349277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 468686508275000000000 * (3811322398312496349277 : Int) = (468686508275000000000 : Int) * 1 * (3811322398312496349277 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082P05AtanMagnitude) = N3.frac (468686508275000000000) (3811322398312496349277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082P05AtanReduced = N3.frac (468686508275000000000) (3811322398312496349277) := rfl
  have hInt14 : (3811322398312496349277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3811322398312496349277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (468686508275000000000 : Int) * 3811322398312496349277 = (468686508275000000000 : Int) * 3811322398312496349277 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082P05AtanMagnitude) = q11EdgeS002G026082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082P05AtanIndex_exact : atIdx q11EdgeS002G026082P05AtanReduced = q11EdgeS002G026082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G026082P05AtanReduced = N3.frac (468686508275000000000) (3811322398312496349277) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3811322398312496349277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811322398312496349276 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (468686508275000000000 : Int) * 8 < (1 : Int) * 3811322398312496349277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61830332112496349276 rfl
  have hBridge13 : q11EdgeS002G026082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082P05AtanIndex]
theorem q11EdgeS002G026082P05AtanRatio_exact : (q11EdgeS002G026082P05AtanReduced - (q11EdgeS002G026082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082P05AtanReduced * ((q11EdgeS002G026082P05AtanIndex : Rat) / 4)) = q11EdgeS002G026082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G026082P05AtanReduced = N3.frac (468686508275000000000) (3811322398312496349277) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3811322398312496349277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3811322398312496349277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((468686508275000000000 : Int) * 1 - (0 : Int) * 3811322398312496349277) * (3811322398312496349277 : Int) = (468686508275000000000 : Int) * 3811322398312496349277 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082P05AtanReduced - ((q11EdgeS002G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (468686508275000000000) (3811322398312496349277) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3811322398312496349277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (468686508275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3811322398312496349277 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082P05AtanReduced * ((q11EdgeS002G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082P05AtanReduced * ((q11EdgeS002G026082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3811322398312496349277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3811322398312496349277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (468686508275000000000 : Int) * 1 * (3811322398312496349277 : Int) = (468686508275000000000 : Int) * 3811322398312496349277 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P05AtanReduced - ((q11EdgeS002G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P05AtanReduced * ((q11EdgeS002G026082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (468686508275000000000) (3811322398312496349277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082P05AtanRatio = N3.frac (468686508275000000000) (3811322398312496349277) := rfl
  have hInt35 : (3811322398312496349277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3811322398312496349277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (468686508275000000000 : Int) * 3811322398312496349277 = (468686508275000000000 : Int) * 3811322398312496349277 := rfl
  have hBridge38 : ((q11EdgeS002G026082P05AtanReduced - ((q11EdgeS002G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P05AtanReduced * ((q11EdgeS002G026082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082P05AtanDown_exact : rdn q11EdgeS002G026082P05AtanRatio = q11EdgeS002G026082P05AtanDown := by
  have hBridge1 : q11EdgeS002G026082P05AtanRatio = N3.frac (468686508275000000000) (3811322398312496349277) := rfl
  have hInt2 : 0 < (3811322398312496349277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (135209308417 : Int) * 3811322398312496349277 ≤ (468686508275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40504611819552035491 rfl
  have hInt4 : (468686508275000000000 : Int) * 1099511627776 < ((135209308417 : Int)+1) * 3811322398312496349277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3770817786492944313785 rfl
  have hBridge5 : (rdn q11EdgeS002G026082P05AtanRatio) = N3.frac (135209308417) 1099511627776 := root129_rdn_cert (135209308417 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135209308417 : Int) * 1099511627776 = (135209308417 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082P05AtanRatio) = q11EdgeS002G026082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082P05AtanUp_exact : rup q11EdgeS002G026082P05AtanRatio = q11EdgeS002G026082P05AtanUp := by
  have hBridge1 : q11EdgeS002G026082P05AtanRatio = N3.frac (468686508275000000000) (3811322398312496349277) := rfl
  have hInt2 : 0 < (3811322398312496349277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((135209308418 : Int)-1) * 3811322398312496349277 < (468686508275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40504611819552035490 rfl
  have hInt4 : (468686508275000000000 : Int) * 1099511627776 ≤ (135209308418 : Int) * 3811322398312496349277 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3770817786492944313786 rfl
  have hBridge5 : (rup q11EdgeS002G026082P05AtanRatio) = N3.frac (135209308418) 1099511627776 := root129_rup_cert (135209308418 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P05AtanUp = N3.frac (67604654209) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135209308418 : Int) * 549755813888 = (67604654209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082P05AtanRatio) = q11EdgeS002G026082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082P05AtanH0 : Rat := ((8902798890197098055395079054931032993906915026083575447319526313933006170479625968408562774397434270122166910430464065949893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G026082P05AtanH1 : Rat := ((2444919607891246314478179910817463258974578122875026143501873983265057411124057116935560531116382523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G026082P05AtanH2 : Rat := ((1211352977065515996269812151591041696889200627692886454935267355284528495813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G026082P05AtanH3 : Rat := ((143007937090255667384598895350403076656962199469119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G026082P05AtanH4 : Rat := ((13133650002017490078354935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G026082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P05AtanP1 : Rat := ((18281557082603427045889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G026082P05AtanP2 : Rat := ((334215329364487526692848898071506325311800321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G026082P05AtanP3 : Rat := ((6109976621657984071801547675271696448336476947514700816533271930369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G026082P05AtanP4 : Rat := ((111699886382212878432944709947182142059187362502040334604325564161389531274280090175703041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G026082P05AtanP5 : Rat := ((2042047849016741939013161081036866841004764863316667288081925256173709453291086281493471766142379378994343848449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G026082P05AtanP6 : Rat := ((37331814317207112232828626333798474491283409377679345583116096267581099372372607671736457726744683115266732258592017913927479584476161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G026082P05AtanH6_exact : hsum (-q11EdgeS002G026082P05AtanDown ^ 2) 6 0 = q11EdgeS002G026082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge8 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (-18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082P05AtanH5_exact : hsum (-q11EdgeS002G026082P05AtanDown ^ 2) 5 1 = q11EdgeS002G026082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge8 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (-18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18281557082603427045889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH6)) = q11EdgeS002G026082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P05AtanDown ^ 2) 5 0 q11EdgeS002G026082P05AtanH6 q11EdgeS002G026082P05AtanH5 q11EdgeS002G026082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_67f7ae872f47a518 : q11EdgeS002G026082P05AtanH4 = N3.frac (13133650002017490078354935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanH4_exact : hsum (-q11EdgeS002G026082P05AtanDown ^ 2) 4 2 = q11EdgeS002G026082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge8 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (-18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P05AtanH4 = N3.frac (13133650002017490078354935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67f7ae872f47a518
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18281557082603427045889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18281557082603427045889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH5) = N3.frac (-18281557082603427045889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18281557082603427045889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13133650002017490078354935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH5)) = N3.frac (13133650002017490078354935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13133650002017490078354935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13133650002017490078354935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH5)) = q11EdgeS002G026082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P05AtanDown ^ 2) 4 1 q11EdgeS002G026082P05AtanH5 q11EdgeS002G026082P05AtanH4 q11EdgeS002G026082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e0f32ac0591c31ee : q11EdgeS002G026082P05AtanH3 = N3.frac (143007937090255667384598895350403076656962199469119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanH3_exact : hsum (-q11EdgeS002G026082P05AtanDown ^ 2) 3 3 = q11EdgeS002G026082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge8 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (-18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P05AtanH3 = N3.frac (143007937090255667384598895350403076656962199469119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e0f32ac0591c31ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P05AtanH4 = N3.frac (13133650002017490078354935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67f7ae872f47a518
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18281557082603427045889 : Int) * (13133650002017490078354935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-240103572214817359652271869786991755567874612215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH4) = N3.frac (-240103572214817359652271869786991755567874612215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-240103572214817359652271869786991755567874612215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143007937090255667384598895350403076656962199469119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH4)) = N3.frac (143007937090255667384598895350403076656962199469119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143007937090255667384598895350403076656962199469119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143007937090255667384598895350403076656962199469119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH4)) = q11EdgeS002G026082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P05AtanDown ^ 2) 3 2 q11EdgeS002G026082P05AtanH4 q11EdgeS002G026082P05AtanH3 q11EdgeS002G026082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1963e0152c0a12d9 : q11EdgeS002G026082P05AtanH2 = N3.frac (1211352977065515996269812151591041696889200627692886454935267355284528495813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanH2_exact : hsum (-q11EdgeS002G026082P05AtanDown ^ 2) 2 4 = q11EdgeS002G026082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge8 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (-18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P05AtanH2 = N3.frac (1211352977065515996269812151591041696889200627692886454935267355284528495813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1963e0152c0a12d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P05AtanH3 = N3.frac (143007937090255667384598895350403076656962199469119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e0f32ac0591c31ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18281557082603427045889 : Int) * (143007937090255667384598895350403076656962199469119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2614407765180868826282603284760166915849142568383496608601148442251401791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH3) = N3.frac (-2614407765180868826282603284760166915849142568383496608601148442251401791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2614407765180868826282603284760166915849142568383496608601148442251401791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211352977065515996269812151591041696889200627692886454935267355284528495813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH3)) = N3.frac (1211352977065515996269812151591041696889200627692886454935267355284528495813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211352977065515996269812151591041696889200627692886454935267355284528495813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211352977065515996269812151591041696889200627692886454935267355284528495813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH3)) = q11EdgeS002G026082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P05AtanDown ^ 2) 2 3 q11EdgeS002G026082P05AtanH3 q11EdgeS002G026082P05AtanH2 q11EdgeS002G026082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_260a44e28c1c3d6c : q11EdgeS002G026082P05AtanH1 = N3.frac (2444919607891246314478179910817463258974578122875026143501873983265057411124057116935560531116382523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanH1_exact : hsum (-q11EdgeS002G026082P05AtanDown ^ 2) 1 5 = q11EdgeS002G026082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge8 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (-18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P05AtanH1 = N3.frac (2444919607891246314478179910817463258974578122875026143501873983265057411124057116935560531116382523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_260a44e28c1c3d6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P05AtanH2 = N3.frac (1211352977065515996269812151591041696889200627692886454935267355284528495813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1963e0152c0a12d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18281557082603427045889 : Int) * (1211352977065515996269812151591041696889200627692886454935267355284528495813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-22145418597404830688070159808369433391545600446907805786959073769606372152582718340960679295362757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH2) = N3.frac (-22145418597404830688070159808369433391545600446907805786959073769606372152582718340960679295362757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-22145418597404830688070159808369433391545600446907805786959073769606372152582718340960679295362757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2444919607891246314478179910817463258974578122875026143501873983265057411124057116935560531116382523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH2)) = N3.frac (2444919607891246314478179910817463258974578122875026143501873983265057411124057116935560531116382523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2444919607891246314478179910817463258974578122875026143501873983265057411124057116935560531116382523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2444919607891246314478179910817463258974578122875026143501873983265057411124057116935560531116382523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH2)) = q11EdgeS002G026082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P05AtanDown ^ 2) 1 4 q11EdgeS002G026082P05AtanH2 q11EdgeS002G026082P05AtanH1 q11EdgeS002G026082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e5c7d597dbfb74af : q11EdgeS002G026082P05AtanH0 = N3.frac (8902798890197098055395079054931032993906915026083575447319526313933006170479625968408562774397434270122166910430464065949893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanH0_exact : hsum (-q11EdgeS002G026082P05AtanDown ^ 2) 0 6 = q11EdgeS002G026082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge8 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (-18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P05AtanH0 = N3.frac (8902798890197098055395079054931032993906915026083575447319526313933006170479625968408562774397434270122166910430464065949893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5c7d597dbfb74af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P05AtanH1 = N3.frac (2444919607891246314478179910817463258974578122875026143501873983265057411124057116935560531116382523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_260a44e28c1c3d6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18281557082603427045889 : Int) * (2444919607891246314478179910817463258974578122875026143501873983265057411124057116935560531116382523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-44696937374040207762680876059403150645515546069684024638708356480337839808728770983158374718243315803237580455105998597947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH1) = N3.frac (-44696937374040207762680876059403150645515546069684024638708356480337839808728770983158374718243315803237580455105998597947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-44696937374040207762680876059403150645515546069684024638708356480337839808728770983158374718243315803237580455105998597947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8902798890197098055395079054931032993906915026083575447319526313933006170479625968408562774397434270122166910430464065949893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH1)) = N3.frac (8902798890197098055395079054931032993906915026083575447319526313933006170479625968408562774397434270122166910430464065949893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8902798890197098055395079054931032993906915026083575447319526313933006170479625968408562774397434270122166910430464065949893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8902798890197098055395079054931032993906915026083575447319526313933006170479625968408562774397434270122166910430464065949893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P05AtanDown ^ 2)) * q11EdgeS002G026082P05AtanH1)) = q11EdgeS002G026082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P05AtanDown ^ 2) 0 5 q11EdgeS002G026082P05AtanH1 q11EdgeS002G026082P05AtanH0 q11EdgeS002G026082P05AtanH1_exact hBridge33
theorem q11EdgeS002G026082P05AtanP0_exact : (q11EdgeS002G026082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G026082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a9e04ac6f1237b7 : q11EdgeS002G026082P05AtanP1 = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanP1_exact : (q11EdgeS002G026082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G026082P05AtanP1 = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a9e04ac6f1237b7
  have hBridge2 : q11EdgeS002G026082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge10 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18281557082603427045889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P05AtanP0 * (q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18281557082603427045889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18281557082603427045889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P05AtanP0 * (q11EdgeS002G026082P05AtanDown ^ 2)) = q11EdgeS002G026082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05AtanDown ^ 2) 0 q11EdgeS002G026082P05AtanP0 q11EdgeS002G026082P05AtanP1 q11EdgeS002G026082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a9e693957ec2f4d8 : q11EdgeS002G026082P05AtanP2 = N3.frac (334215329364487526692848898071506325311800321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanP2_exact : (q11EdgeS002G026082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G026082P05AtanP2 = N3.frac (334215329364487526692848898071506325311800321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9e693957ec2f4d8
  have hBridge2 : q11EdgeS002G026082P05AtanP1 = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a9e04ac6f1237b7
  have hBridge3 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge10 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18281557082603427045889 : Int) * (18281557082603427045889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (334215329364487526692848898071506325311800321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P05AtanP1 * (q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (334215329364487526692848898071506325311800321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (334215329364487526692848898071506325311800321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (334215329364487526692848898071506325311800321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P05AtanP1 * (q11EdgeS002G026082P05AtanDown ^ 2)) = q11EdgeS002G026082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05AtanDown ^ 2) 1 q11EdgeS002G026082P05AtanP1 q11EdgeS002G026082P05AtanP2 q11EdgeS002G026082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c30e141f6499a1fe : q11EdgeS002G026082P05AtanP3 = N3.frac (6109976621657984071801547675271696448336476947514700816533271930369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanP3_exact : (q11EdgeS002G026082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G026082P05AtanP3 = N3.frac (6109976621657984071801547675271696448336476947514700816533271930369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c30e141f6499a1fe
  have hBridge2 : q11EdgeS002G026082P05AtanP2 = N3.frac (334215329364487526692848898071506325311800321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9e693957ec2f4d8
  have hBridge3 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge10 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (334215329364487526692848898071506325311800321 : Int) * (18281557082603427045889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6109976621657984071801547675271696448336476947514700816533271930369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P05AtanP2 * (q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (6109976621657984071801547675271696448336476947514700816533271930369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6109976621657984071801547675271696448336476947514700816533271930369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6109976621657984071801547675271696448336476947514700816533271930369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P05AtanP2 * (q11EdgeS002G026082P05AtanDown ^ 2)) = q11EdgeS002G026082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05AtanDown ^ 2) 2 q11EdgeS002G026082P05AtanP2 q11EdgeS002G026082P05AtanP3 q11EdgeS002G026082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1426a8e667ff41dd : q11EdgeS002G026082P05AtanP4 = N3.frac (111699886382212878432944709947182142059187362502040334604325564161389531274280090175703041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanP4_exact : (q11EdgeS002G026082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G026082P05AtanP4 = N3.frac (111699886382212878432944709947182142059187362502040334604325564161389531274280090175703041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1426a8e667ff41dd
  have hBridge2 : q11EdgeS002G026082P05AtanP3 = N3.frac (6109976621657984071801547675271696448336476947514700816533271930369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c30e141f6499a1fe
  have hBridge3 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge10 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6109976621657984071801547675271696448336476947514700816533271930369 : Int) * (18281557082603427045889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (111699886382212878432944709947182142059187362502040334604325564161389531274280090175703041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P05AtanP3 * (q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (111699886382212878432944709947182142059187362502040334604325564161389531274280090175703041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111699886382212878432944709947182142059187362502040334604325564161389531274280090175703041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (111699886382212878432944709947182142059187362502040334604325564161389531274280090175703041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P05AtanP3 * (q11EdgeS002G026082P05AtanDown ^ 2)) = q11EdgeS002G026082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05AtanDown ^ 2) 3 q11EdgeS002G026082P05AtanP3 q11EdgeS002G026082P05AtanP4 q11EdgeS002G026082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d967133f7b64e0fe : q11EdgeS002G026082P05AtanP5 = N3.frac (2042047849016741939013161081036866841004764863316667288081925256173709453291086281493471766142379378994343848449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanP5_exact : (q11EdgeS002G026082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G026082P05AtanP5 = N3.frac (2042047849016741939013161081036866841004764863316667288081925256173709453291086281493471766142379378994343848449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d967133f7b64e0fe
  have hBridge2 : q11EdgeS002G026082P05AtanP4 = N3.frac (111699886382212878432944709947182142059187362502040334604325564161389531274280090175703041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1426a8e667ff41dd
  have hBridge3 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge10 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111699886382212878432944709947182142059187362502040334604325564161389531274280090175703041 : Int) * (18281557082603427045889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2042047849016741939013161081036866841004764863316667288081925256173709453291086281493471766142379378994343848449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P05AtanP4 * (q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (2042047849016741939013161081036866841004764863316667288081925256173709453291086281493471766142379378994343848449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2042047849016741939013161081036866841004764863316667288081925256173709453291086281493471766142379378994343848449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2042047849016741939013161081036866841004764863316667288081925256173709453291086281493471766142379378994343848449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P05AtanP4 * (q11EdgeS002G026082P05AtanDown ^ 2)) = q11EdgeS002G026082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05AtanDown ^ 2) 4 q11EdgeS002G026082P05AtanP4 q11EdgeS002G026082P05AtanP5 q11EdgeS002G026082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a0ed6f4091ecd475 : q11EdgeS002G026082P05AtanP6 = N3.frac (37331814317207112232828626333798474491283409377679345583116096267581099372372607671736457726744683115266732258592017913927479584476161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanP6_exact : (q11EdgeS002G026082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G026082P05AtanP6 = N3.frac (37331814317207112232828626333798474491283409377679345583116096267581099372372607671736457726744683115266732258592017913927479584476161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a0ed6f4091ecd475
  have hBridge2 : q11EdgeS002G026082P05AtanP5 = N3.frac (2042047849016741939013161081036866841004764863316667288081925256173709453291086281493471766142379378994343848449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d967133f7b64e0fe
  have hBridge3 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135209308417 : Int) * (135209308417 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18281557082603427045889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P05AtanDown ^ 2) = (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanDown) := pow_two q11EdgeS002G026082P05AtanDown
  have hBridge10 : (q11EdgeS002G026082P05AtanDown ^ 2) = N3.frac (18281557082603427045889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2042047849016741939013161081036866841004764863316667288081925256173709453291086281493471766142379378994343848449 : Int) * (18281557082603427045889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (37331814317207112232828626333798474491283409377679345583116096267581099372372607671736457726744683115266732258592017913927479584476161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P05AtanP5 * (q11EdgeS002G026082P05AtanDown ^ 2)) = N3.frac (37331814317207112232828626333798474491283409377679345583116096267581099372372607671736457726744683115266732258592017913927479584476161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37331814317207112232828626333798474491283409377679345583116096267581099372372607671736457726744683115266732258592017913927479584476161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (37331814317207112232828626333798474491283409377679345583116096267581099372372607671736457726744683115266732258592017913927479584476161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P05AtanP5 * (q11EdgeS002G026082P05AtanDown ^ 2)) = q11EdgeS002G026082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P05AtanDown ^ 2) 5 q11EdgeS002G026082P05AtanP5 q11EdgeS002G026082P05AtanP6 q11EdgeS002G026082P05AtanP5_exact hBridge19
def q11EdgeS002G026082P05AtanSeries : QI := ⟨((18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023 : Rat) / (45045 * 2 ^ 520)), ((18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G026082P05AtanShifted : QI := ⟨((18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023 : Rat) / (45045 * 2 ^ 520)), ((18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G026082P05AtanPositive : QI := ⟨((4271441601412856561472010548651589416729495903111695491028249402735333899497404727983558775961802601758054480829533398637322968040822128629646233390252752652981480253802249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4271441601416205848374949605529301032031559356997046828338194360292430364102185129285099336906627184635761122599634934180564938847947371937718469926534522237421205991582499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G026082P05AtanValue : QI := ⟨((1592574951659 : Rat) / 1099511627776), ((1592574951661 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_77d51b784e09be6f : q11EdgeS002G026082P05AtanSeries.lo = N3.frac (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97cbda7807985fc8 : q11EdgeS002G026082P05AtanSeries.hi = N3.frac (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanSeries_exact : atser q11EdgeS002G026082P05AtanRatio = q11EdgeS002G026082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082P05AtanRatio q11EdgeS002G026082P05AtanDown q11EdgeS002G026082P05AtanUp q11EdgeS002G026082P05AtanH0 q11EdgeS002G026082P05AtanP6 q11EdgeS002G026082P05AtanSeries
    q11EdgeS002G026082P05AtanDown_exact q11EdgeS002G026082P05AtanUp_exact q11EdgeS002G026082P05AtanH0_exact q11EdgeS002G026082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P05AtanDown = N3.frac (135209308417) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082P05AtanUp = N3.frac (67604654209) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G026082P05AtanH0 = N3.frac (8902798890197098055395079054931032993906915026083575447319526313933006170479625968408562774397434270122166910430464065949893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5c7d597dbfb74af
  have hBridge7 : q11EdgeS002G026082P05AtanP6 = N3.frac (37331814317207112232828626333798474491283409377679345583116096267581099372372607671736457726744683115266732258592017913927479584476161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a0ed6f4091ecd475
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (135209308417 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135209308417 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (135209308417 : Int) * (8902798890197098055395079054931032993906915026083575447319526313933006170479625968408562774397434270122166910430464065949893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1203741280919184748890304194722266924737562955550745752274714569326914995580343828377355662827207881562433354060744630125454910705149381 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanH0) = N3.frac (1203741280919184748890304194722266924737562955550745752274714569326914995580343828377355662827207881562433354060744630125454910705149381) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (135209308417 : Int) * (37331814317207112232828626333798474491283409377679345583116096267581099372372607671736457726744683115266732258592017913927479584476161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5047608795781432707954459250273005928616045676701916672678270968160435423599053039730355006718504568747031963171731148298609546908908258033147137 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanP6) = N3.frac (5047608795781432707954459250273005928616045676701916672678270968160435423599053039730355006718504568747031963171731148298609546908908258033147137) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5047608795781432707954459250273005928616045676701916672678270968160435423599053039730355006718504568747031963171731148298609546908908258033147137 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5047608795781432707954459250273005928616045676701916672678270968160435423599053039730355006718504568747031963171731148298609546908908258033147137 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanP6) / (13 : Rat)) = N3.frac (5047608795781432707954459250273005928616045676701916672678270968160435423599053039730355006718504568747031963171731148298609546908908258033147137) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1203741280919184748890304194722266924737562955550745752274714569326914995580343828377355662827207881562433354060744630125454910705149381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5047608795781432707954459250273005928616045676701916672678270968160435423599053039730355006718504568747031963171731148298609546908908258033147137 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanH0) - ((q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanP6) / (13 : Rat))) = N3.frac (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1203741280919184748890304194722266924737562955550745752274714569326914995580343828377355662827207881562433354060744630125454910705149381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5047608795781432707954459250273005928616045676701916672678270968160435423599053039730355006718504568747031963171731148298609546908908258033147137 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18918040890326947034880624996118845264688941441709932060279166498109937375447919328377673206649095359259754634618913008654162910152059745173522466079976077431433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanH0) + ((q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanP6) / (13 : Rat))) = N3.frac (18918040890326947034880624996118845264688941441709932060279166498109937375447919328377673206649095359259754634618913008654162910152059745173522466079976077431433) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((67604654209 : Int) * 1099511627776 - (135209308417 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G026082P05AtanUp - q11EdgeS002G026082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18918040890326947034880624996118845264688941441709932060279166498109937375447919328377673206649095359259754634618913008654162910152059745173522466079976077431433 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanH0) + ((q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P05AtanUp - q11EdgeS002G026082P05AtanDown)) = N3.frac (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082P05AtanSeries.lo = N3.frac (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77d51b784e09be6f
  have hBridge52 : q11EdgeS002G026082P05AtanSeries.hi = N3.frac (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97cbda7807985fc8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanH0) - ((q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanP6) / (13 : Rat))) = q11EdgeS002G026082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanH0) + ((q11EdgeS002G026082P05AtanDown * q11EdgeS002G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P05AtanUp - q11EdgeS002G026082P05AtanDown)) = q11EdgeS002G026082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f2851601e55747fc : q11EdgeS002G026082P05AtanShifted.lo = N3.frac (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7230ada851dfd9be : q11EdgeS002G026082P05AtanShifted.hi = N3.frac (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanShifted_exact : atanS q11EdgeS002G026082P05AtanReduced = q11EdgeS002G026082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082P05AtanReduced q11EdgeS002G026082P05AtanRatio q11EdgeS002G026082P05AtanIndex q11EdgeS002G026082P05AtanSeries q11EdgeS002G026082P05AtanShifted
    q11EdgeS002G026082P05AtanIndex_exact q11EdgeS002G026082P05AtanRatio_exact q11EdgeS002G026082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P05AtanSeries.lo = N3.frac (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77d51b784e09be6f
  have hBridge5 : q11EdgeS002G026082P05AtanSeries.hi = N3.frac (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97cbda7807985fc8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082P05AtanSeries.lo) = N3.frac (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082P05AtanSeries.hi) = N3.frac (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082P05AtanShifted.lo = N3.frac (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2851601e55747fc
  have hBridge17 : q11EdgeS002G026082P05AtanShifted.hi = N3.frac (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7230ada851dfd9be
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082P05AtanSeries.lo) = q11EdgeS002G026082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082P05AtanSeries.hi) = q11EdgeS002G026082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1a8ac54bd9adca64 : q11EdgeS002G026082P05AtanPositive.lo = N3.frac (4271441601412856561472010548651589416729495903111695491028249402735333899497404727983558775961802601758054480829533398637322968040822128629646233390252752652981480253802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a53dba32151b2888 : q11EdgeS002G026082P05AtanPositive.hi = N3.frac (4271441601416205848374949605529301032031559356997046828338194360292430364102185129285099336906627184635761122599634934180564938847947371937718469926534522237421205991582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P05AtanPositive_exact : atanP q11EdgeS002G026082P05AtanMagnitude = q11EdgeS002G026082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082P05AtanMagnitude q11EdgeS002G026082P05AtanReduced q11EdgeS002G026082P05AtanShifted q11EdgeS002G026082P05AtanPositive
    q11EdgeS002G026082P05AtanReduced_exact q11EdgeS002G026082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P05AtanMagnitude = N3.frac (3811322398312496349277) (468686508275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (468686508275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468686508274999999999 rfl
  have hInt7 : (1 : Int) * 468686508275000000000 < (3811322398312496349277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3342635890037496349276 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082P05AtanShifted.lo = N3.frac (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2851601e55747fc
  have hBridge24 : q11EdgeS002G026082P05AtanShifted.hi = N3.frac (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7230ada851dfd9be
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18918040890467566198329608866181429311904974617952377663615510123600388100694244198352809549007414547672249630459807412766526671480385199237996006891597918409353 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4271441601412856561472010548651589416729495903111695491028249402735333899497404727983558775961802601758054480829533398637322968040822128629646233390252752652981480253802249307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P05AtanShifted.hi) = N3.frac (4271441601412856561472010548651589416729495903111695491028249402735333899497404727983558775961802601758054480829533398637322968040822128629646233390252752652981480253802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18918040890291967105925859667452720862084549510624622863739622215568276957638567510892131769083763999063195397957496077149382813294350381013443731851806367772023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4271441601416205848374949605529301032031559356997046828338194360292430364102185129285099336906627184635761122599634934180564938847947371937718469926534522237421205991582499749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P05AtanShifted.lo) = N3.frac (4271441601416205848374949605529301032031559356997046828338194360292430364102185129285099336906627184635761122599634934180564938847947371937718469926534522237421205991582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082P05AtanPositive.lo = N3.frac (4271441601412856561472010548651589416729495903111695491028249402735333899497404727983558775961802601758054480829533398637322968040822128629646233390252752652981480253802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a8ac54bd9adca64
  have hBridge46 : q11EdgeS002G026082P05AtanPositive.hi = N3.frac (4271441601416205848374949605529301032031559356997046828338194360292430364102185129285099336906627184635761122599634934180564938847947371937718469926534522237421205991582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a53dba32151b2888
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4271441601412856561472010548651589416729495903111695491028249402735333899497404727983558775961802601758054480829533398637322968040822128629646233390252752652981480253802249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4271441601412856561472010548651589416729495903111695491028249402735333899497404727983558775961802601758054480829533398637322968040822128629646233390252752652981480253802249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P05AtanShifted.hi) = q11EdgeS002G026082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4271441601416205848374949605529301032031559356997046828338194360292430364102185129285099336906627184635761122599634934180564938847947371937718469926534522237421205991582499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4271441601416205848374949605529301032031559356997046828338194360292430364102185129285099336906627184635761122599634934180564938847947371937718469926534522237421205991582499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P05AtanShifted.lo) = q11EdgeS002G026082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082P05AtanValue_exact : atanI q11EdgeS002G026082P05AtanArgument = q11EdgeS002G026082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082P05AtanArgument q11EdgeS002G026082P05AtanMagnitude q11EdgeS002G026082P05AtanPositive q11EdgeS002G026082P05AtanValue
    q11EdgeS002G026082P05AtanMagnitude_exact q11EdgeS002G026082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P05AtanArgument = N3.frac (3811322398312496349277) (468686508275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (468686508275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468686508274999999999 rfl
  have hInt7 : (0 : Int) * 468686508275000000000 ≤ (3811322398312496349277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3811322398312496349277 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P05AtanPositive.lo = N3.frac (4271441601412856561472010548651589416729495903111695491028249402735333899497404727983558775961802601758054480829533398637322968040822128629646233390252752652981480253802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a8ac54bd9adca64
  have hBridge10 : q11EdgeS002G026082P05AtanPositive.hi = N3.frac (4271441601416205848374949605529301032031559356997046828338194360292430364102185129285099336906627184635761122599634934180564938847947371937718469926534522237421205991582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a53dba32151b2888
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1592574951659 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4271441601412856561472010548651589416729495903111695491028249402735333899497404727983558775961802601758054480829533398637322968040822128629646233390252752652981480253802249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1255512736021250906696545002310563166901702791098916894785211610584832577794753128034736153000674956549557296460564637584843397289044509906262701865286907840112748749737951232 rfl
  have hInt13 : (4271441601412856561472010548651589416729495903111695491028249402735333899497404727983558775961802601758054480829533398637322968040822128629646233390252752652981480253802249307 : Int) * 1099511627776 < ((1592574951659 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1693484862632383303998337595561420909330270028181280174060285582932974359386218178459601873175732098627676517269954230387360429133143640695480968639981930559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G026082P05AtanPositive.lo) = N3.frac (1592574951659) 1099511627776 := root129_rdn_cert (1592574951659 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1592574951661 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4271441601416205848374949605529301032031559356997046828338194360292430364102185129285099336906627184635761122599634934180564938847947371937718469926534522237421205991582499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1989095031906976842140608719112677203793090539134741142506080674923893186693153002472607769471715935823176796677145527997188379625412193904587589741107996345878453218101428223 rfl
  have hInt17 : (4271441601416205848374949605529301032031559356997046828338194360292430364102185129285099336906627184635761122599634934180564938847947371937718469926534522237421205991582499749 : Int) * 1099511627776 ≤ (1592574951661 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 959902566746657368554273878759306872438882280145455926339416518593913750487818304021730256704691119354057017053373339975015446796775956697156080764160842054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G026082P05AtanPositive.hi) = N3.frac (1592574951661) 1099511627776 := root129_rup_cert (1592574951661 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082P05AtanValue.lo = N3.frac (1592574951659) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G026082P05AtanValue.hi = N3.frac (1592574951661) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1592574951659 : Int) * 1099511627776 = (1592574951659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082P05AtanPositive.lo) = q11EdgeS002G026082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1592574951661 : Int) * 1099511627776 = (1592574951661 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082P05AtanPositive.hi) = q11EdgeS002G026082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082P05 : EV := ⟨⟨((-332492906119 : Rat) / 549755813888), ((-664985812235 : Rat) / 1099511627776)⟩, ⟨((232277422937 : Rat) / 549755813888), ((464554845875 : Rat) / 1099511627776)⟩, ⟨((1592574951659 : Rat) / 1099511627776), ((1592574951661 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G026082P05AtU_exact : edge q11EdgeS002G026082P05U q11EdgeS002G026082Y = q11EdgeS002G026082P05 := by
  refine q11Edge082_exact q11EdgeS002G026082P05U q11EdgeS002G026082Y q11EdgeS002G026082P05LogArgument q11EdgeS002G026082P05AtanArgument q11EdgeS002G026082P05LogValue q11EdgeS002G026082P05AtanValue q11EdgeS002G026082P05
    q11EdgeS002G026082P05LogArgument_exact q11EdgeS002G026082P05AtanArgument_exact q11EdgeS002G026082P05LogValue_exact q11EdgeS002G026082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P05U = N3.frac (3811322398312496349277) (2516755366452890802500) := rfl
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
  have hInt18 : (0 : Int) * 2516755366452890802500 ≤ (3811322398312496349277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3811322398312496349277 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082P05LogValue.lo = N3.frac (232277422937) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G026082P05LogValue.hi = N3.frac (464554845875) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (232277422937 : Int) * (549755813888 : Int) = (232277422937 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.lo) = N3.frac (232277422937) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (464554845875 : Int) * (1099511627776 : Int) = (464554845875 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.hi) = N3.frac (464554845875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082P05AtanValue.lo = N3.frac (1592574951659) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G026082P05AtanValue.hi = N3.frac (1592574951661) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((232277422937 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-317478390951 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.lo) - (1 : Rat)) = N3.frac (-317478390951) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1383600894841300674738776965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3811322398312496349277 : Int) * (-317478390951 : Int) * (1383600894841300674738776965120000 : Int) = (-1210012502411757658644523652192427 : Int) * 2516755366452890802500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1210012502411757658644523652192427) (1383600894841300674738776965120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (1592574951659 : Int) * (8647505592758129217117356032 : Int) = (2332557478935261338994453125 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082P05AtanValue.lo) = N3.frac (2332557478935261338994453125) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1383600894841300674738776965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1383600894841300674738776965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1210012502411757658644523652192427 : Int) * 8647505592758129217117356032 + (2332557478935261338994453125 : Int) * 1383600894841300674738776965120000) * (1383600894841300674738776965120000 : Int) = (-836803305782115844405411152192427 : Int) * 1383600894841300674738776965120000 * 8647505592758129217117356032 := rfl
  have hBridge57 : ((q11EdgeS002G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P05AtanValue.lo)) = N3.frac (-836803305782115844405411152192427) (1383600894841300674738776965120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((464554845875 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-634956781901 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.hi) - (1 : Rat)) = N3.frac (-634956781901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2516755366452890802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2767201789682601349477553930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3811322398312496349277 : Int) * (-634956781901 : Int) * (2767201789682601349477553930240000 : Int) = (-2420025004819703994890734808035577 : Int) * 2516755366452890802500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2420025004819703994890734808035577) (2767201789682601349477553930240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (1592574951661 : Int) * (8647505592758129217117356032 : Int) = (2332557478938190629671171875 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082P05AtanValue.hi) = N3.frac (2332557478938190629671171875) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2767201789682601349477553930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2767201789682601349477553930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2420025004819703994890734808035577 : Int) * 8647505592758129217117356032 + (2332557478938190629671171875 : Int) * 2767201789682601349477553930240000) * (2767201789682601349477553930240000 : Int) = (-1673606611559482993395959808035577 : Int) * 2767201789682601349477553930240000 * 8647505592758129217117356032 := rfl
  have hBridge77 : ((q11EdgeS002G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P05AtanValue.hi)) = N3.frac (-1673606611559482993395959808035577) (2767201789682601349477553930240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1383600894841300674738776965120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-664985812238 : Int) * 1383600894841300674738776965120000 ≤ (-836803305782115844405411152192427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 433888427948689815408713188507648 rfl
  have hInt80 : (-836803305782115844405411152192427 : Int) * 1099511627776 < ((-664985812238 : Int)+1) * 1383600894841300674738776965120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949712466892610859330063776612351 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P05AtanValue.lo))) = N3.frac (-664985812238) 1099511627776 := root129_rdn_cert (-664985812238 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2767201789682601349477553930240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-664985812235 : Int)-1) * 2767201789682601349477553930240000 < (-1673606611559482993395959808035577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554619101940067916070730227253247 rfl
  have hInt84 : (-1673606611559482993395959808035577 : Int) * 1099511627776 ≤ (-664985812235 : Int) * 2767201789682601349477553930240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212582687742533433406823702986752 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P05AtanValue.hi))) = N3.frac (-664985812235) 1099511627776 := root129_rup_cert (-664985812235 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082P05.g.lo = N3.frac (-332492906119) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-664985812238 : Int) * 549755813888 = (-332492906119 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P05AtanValue.lo))) = q11EdgeS002G026082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082P05.g.hi = N3.frac (-664985812235) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-664985812235 : Int) * 1099511627776 = (-664985812235 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P05AtanValue.hi))) = q11EdgeS002G026082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082P05.l.lo = N3.frac (232277422937) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (232277422937 : Int) * 549755813888 = (232277422937 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.lo) = q11EdgeS002G026082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082P05.l.hi = N3.frac (464554845875) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (464554845875 : Int) * 1099511627776 = (464554845875 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P05LogValue.hi) = q11EdgeS002G026082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082P05.a.lo = N3.frac (1592574951659) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1592574951659 : Int) * 1099511627776 = (1592574951659 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G026082P05AtanValue.lo = q11EdgeS002G026082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082P05.a.hi = N3.frac (1592574951661) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1592574951661 : Int) * 1099511627776 = (1592574951661 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G026082P05AtanValue.hi = q11EdgeS002G026082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082P05_exact : edge (q11EdgeS002G026082X - pinnedEdge 5) q11EdgeS002G026082Y = q11EdgeS002G026082P05 := by
  rw [q11EdgeS002G026082P05U_exact]
  exact q11EdgeS002G026082P05AtU_exact

end Li2Lean.P0.Q11Data
end
