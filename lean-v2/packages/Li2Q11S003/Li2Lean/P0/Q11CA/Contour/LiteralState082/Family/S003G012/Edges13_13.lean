/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082F04U : Rat := ((34807021163246413259221 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082F04LogArgument : Rat := ((1213186543862183299944381523282365915741526841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082F04AtanArgument : Rat := ((34807021163246413259221 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082F04U_exact : q11EdgeS003G012082X + frequencyEdge 4 = q11EdgeS003G012082F04U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 2 + (9 : Int) * 5063226162868732645000) * (5063226162868732645000 : Int) = (34807021163246413259221 : Int) * 5063226162868732645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G012082X + frequencyEdge 4) = N3.frac (34807021163246413259221) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082F04U = N3.frac (34807021163246413259221) (5063226162868732645000) := rfl
  have hInt9 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34807021163246413259221 : Int) * 5063226162868732645000 = (34807021163246413259221 : Int) * 5063226162868732645000 := rfl
  have hBridge12 : (q11EdgeS003G012082X + frequencyEdge 4) = q11EdgeS003G012082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082F04LogArgument_exact : q11EdgeS003G012082F04U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082F04LogArgument := by
  have hBridge1 : q11EdgeS003G012082F04U = N3.frac (34807021163246413259221) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34807021163246413259221 : Int) * (34807021163246413259221 : Int) * (25636259176358429956649613388488696025000000 : Int) = (1211528722258683695626159023282365915741526841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082F04U * q11EdgeS003G012082F04U) = N3.frac (1211528722258683695626159023282365915741526841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04U ^ 2) = (q11EdgeS003G012082F04U * q11EdgeS003G012082F04U) := pow_two q11EdgeS003G012082F04U
  have hBridge8 : (q11EdgeS003G012082F04U ^ 2) = N3.frac (1211528722258683695626159023282365915741526841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1211528722258683695626159023282365915741526841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (1213186543862183299944381523282365915741526841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082F04U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (1213186543862183299944381523282365915741526841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082F04LogArgument = N3.frac (1213186543862183299944381523282365915741526841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1213186543862183299944381523282365915741526841 : Int) * 25636259176358429956649613388488696025000000 = (1213186543862183299944381523282365915741526841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082F04U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082F04AtanArgument_exact : q11EdgeS003G012082F04U / q11EdgeS003G012082Y = q11EdgeS003G012082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G012082F04U = N3.frac (34807021163246413259221) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34807021163246413259221 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (34807021163246413259221 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082F04U / q11EdgeS003G012082Y) = N3.frac (34807021163246413259221) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082F04AtanArgument = N3.frac (34807021163246413259221) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34807021163246413259221 : Int) * 1287564213350000000000 = (34807021163246413259221 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082F04U / q11EdgeS003G012082Y) = q11EdgeS003G012082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082F04LogK : Int := 6
def q11EdgeS003G012082F04LogDown : Rat := ((25406380929 : Rat) / 34359738368)
def q11EdgeS003G012082F04LogUp : Rat := ((813004189729 : Rat) / 1099511627776)
def q11EdgeS003G012082F04LogY : Rat := ((-8953357439 : Rat) / 59766119297)
theorem q11EdgeS003G012082F04LogK_exact : logRed q11EdgeS003G012082F04LogArgument = q11EdgeS003G012082F04LogK := by
  have hBridge1 : q11EdgeS003G012082F04LogArgument = N3.frac (1213186543862183299944381523282365915741526841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7737080996352028097516711288554906779685239 : Int) * 1213186543862183299944381523282365915741526841 + (366142442583911649880176953656170450454579330 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082F04LogArgument.num = (1213186543862183299944381523282365915741526841 : Int) ∧ q11EdgeS003G012082F04LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (-7737080996352028097516711288554906779685239) (366142442583911649880176953656170450454579330) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1213186543862183299944381523282365915741526841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1213186543862183299944381523282365915741526841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1213186543862183299944381523282365915741526841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (820360293643469758612787628431638272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1213186543862183299944381523282365915741526841 : Int) * 1 * (820360293643469758612787628431638272800000000 : Int) = (1213186543862183299944381523282365915741526841 : Int) * 25636259176358429956649613388488696025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082F04LogArgument / pow2z (5 : Int)) = N3.frac (1213186543862183299944381523282365915741526841) (820360293643469758612787628431638272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (820360293643469758612787628431638272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820360293643469758612787628431638272799999999 rfl
  have hInt41 : (4 : Int) * 820360293643469758612787628431638272800000000 < (1213186543862183299944381523282365915741526841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358118457012670865381994056120544656024580522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G012082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G012082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1213186543862183299944381523282365915741526841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G012082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G012082F04LogDown_exact : rdn (q11EdgeS003G012082F04LogArgument / pow2z q11EdgeS003G012082F04LogK) = q11EdgeS003G012082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G012082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F04LogArgument = N3.frac (1213186543862183299944381523282365915741526841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1640720587286939517225575256863276545600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1213186543862183299944381523282365915741526841 : Int) * 1 * (1640720587286939517225575256863276545600000000 : Int) = (1213186543862183299944381523282365915741526841 : Int) * 25636259176358429956649613388488696025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F04LogArgument / pow2z q11EdgeS003G012082F04LogK) = N3.frac (1213186543862183299944381523282365915741526841) (1640720587286939517225575256863276545600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1640720587286939517225575256863276545600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (813004189728 : Int) * 1640720587286939517225575256863276545600000000 ≤ (1213186543862183299944381523282365915741526841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 582221892207868624958971658712195430705135616 rfl
  have hInt18 : (1213186543862183299944381523282365915741526841 : Int) * 1099511627776 < ((813004189728 : Int)+1) * 1640720587286939517225575256863276545600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1058498695079070892266603598151081114894864383 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082F04LogArgument / pow2z q11EdgeS003G012082F04LogK)) = N3.frac (813004189728) 1099511627776 := root129_rdn_cert (813004189728 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082F04LogDown = N3.frac (25406380929) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813004189728 : Int) * 34359738368 = (25406380929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082F04LogArgument / pow2z q11EdgeS003G012082F04LogK)) = q11EdgeS003G012082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082F04LogUp_exact : rup (q11EdgeS003G012082F04LogArgument / pow2z q11EdgeS003G012082F04LogK) = q11EdgeS003G012082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G012082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F04LogArgument = N3.frac (1213186543862183299944381523282365915741526841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1640720587286939517225575256863276545600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1213186543862183299944381523282365915741526841 : Int) * 1 * (1640720587286939517225575256863276545600000000 : Int) = (1213186543862183299944381523282365915741526841 : Int) * 25636259176358429956649613388488696025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F04LogArgument / pow2z q11EdgeS003G012082F04LogK) = N3.frac (1213186543862183299944381523282365915741526841) (1640720587286939517225575256863276545600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1640720587286939517225575256863276545600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((813004189729 : Int)-1) * 1640720587286939517225575256863276545600000000 < (1213186543862183299944381523282365915741526841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582221892207868624958971658712195430705135615 rfl
  have hInt18 : (1213186543862183299944381523282365915741526841 : Int) * 1099511627776 ≤ (813004189729 : Int) * 1640720587286939517225575256863276545600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1058498695079070892266603598151081114894864384 rfl
  have hBridge19 : (rup (q11EdgeS003G012082F04LogArgument / pow2z q11EdgeS003G012082F04LogK)) = N3.frac (813004189729) 1099511627776 := root129_rup_cert (813004189729 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082F04LogUp = N3.frac (813004189729) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813004189729 : Int) * 1099511627776 = (813004189729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082F04LogArgument / pow2z q11EdgeS003G012082F04LogK)) = q11EdgeS003G012082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082F04LogY_exact : logCoordinate q11EdgeS003G012082F04LogDown = q11EdgeS003G012082F04LogY := by
  have hBridge1 : q11EdgeS003G012082F04LogDown = N3.frac (25406380929) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((25406380929 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-8953357439 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082F04LogDown - (1 : Rat)) = N3.frac (-8953357439) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((25406380929 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (59766119297 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082F04LogDown + (1 : Rat)) = N3.frac (59766119297) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8953357439 : Int) * 34359738368 * (59766119297 : Int) = (-8953357439 : Int) * 34359738368 * (59766119297 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082F04LogDown - (1 : Rat)) / (q11EdgeS003G012082F04LogDown + (1 : Rat))) = N3.frac (-8953357439) (59766119297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082F04LogDown = ((q11EdgeS003G012082F04LogDown - (1 : Rat)) / (q11EdgeS003G012082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082F04LogDown = N3.frac (-8953357439) (59766119297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt23 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8953357439 : Int) * 59766119297 = (-8953357439 : Int) * 59766119297 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082F04LogDown = q11EdgeS003G012082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082F04LogH0 : Rat := ((2030180546718872662280936976316638822923838977866031260919423868968429936590846046732762909926221645251294666092 : Rat) / 2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785)
def q11EdgeS003G012082F04LogH1 : Rat := ((190601105761095713716804533799117979254308818856248828026130194022493718695085303966212067 : Rat) / 564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865)
def q11EdgeS003G012082F04LogH2 : Rat := ((32099028710804872315771081536425925006582432713502762199112066066272 : Rat) / 157918708338568382737975367203609877101040045330827417943020170254985)
def q11EdgeS003G012082F04LogH3 : Rat := ((1285604465104058086273058721223735465104585455 : Rat) / 8842060131709161017524839661367791699295946933)
def q11EdgeS003G012082F04LogH4 : Rat := ((40013342658930063264788 : Rat) / 353626912566500341646691)
def q11EdgeS003G012082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082F04LogP1 : Rat := ((80162609430496638721 : Rat) / 3571989015823235774209)
def q11EdgeS003G012082F04LogP2 : Rat := ((6426043950706348636538922128079196515841 : Rat) / 12759105529161848510136853768207491629575681)
def q11EdgeS003G012082F04LogP3 : Rat := ((515128451403678620621051229579827850559986741324964930479361 : Rat) / 45575384801895637153816844791806602337962495044971837790193411329)
def q11EdgeS003G012082F04LogP4 : Rat := ((41294040856409657265342307357669286099410627001913895379452706947417353763937281 : Rat) / 162794773904288454282121281861434900997243847478121679650885457148375987618280106613761)
def q11EdgeS003G012082F04LogP5 : Rat := ((3310238068979338287077646296804166257847284009335229830440987575735444079040997844645686177160057601 : Rat) / 581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049)
def q11EdgeS003G012082F04LogP6 : Rat := ((265357321445552086247633984516718810009131708144393134180646012300394207651359700759585901830160074346457927849246968321 : Rat) / 2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241)
theorem q11EdgeS003G012082F04LogH6_exact : hsum (q11EdgeS003G012082F04LogY ^ 2) 6 0 = q11EdgeS003G012082F04LogH6 := by
  have hBridge1 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt2 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge6 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge8 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082F04LogH5_exact : hsum (q11EdgeS003G012082F04LogY ^ 2) 5 1 = q11EdgeS003G012082F04LogH5 := by
  have hBridge1 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt2 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge6 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge8 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80162609430496638721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3571989015823235774209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH6)) = q11EdgeS003G012082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 5 0 q11EdgeS003G012082F04LogH6 q11EdgeS003G012082F04LogH5 q11EdgeS003G012082F04LogH6_exact hBridge32
theorem q11EdgeS003G012082F04LogH4_exact : hsum (q11EdgeS003G012082F04LogY ^ 2) 4 2 = q11EdgeS003G012082F04LogH4 := by
  have hBridge1 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt2 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge6 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge8 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F04LogH4 = N3.frac (40013342658930063264788) (353626912566500341646691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39291879174055593516299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80162609430496638721 : Int) * (1 : Int) * (39291879174055593516299 : Int) = (80162609430496638721 : Int) * 3571989015823235774209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH5) = N3.frac (80162609430496638721) (39291879174055593516299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39291879174055593516299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353626912566500341646691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39291879174055593516299 + (80162609430496638721 : Int) * 9) * (353626912566500341646691 : Int) = (40013342658930063264788 : Int) * 9 * 39291879174055593516299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH5)) = N3.frac (40013342658930063264788) (353626912566500341646691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353626912566500341646691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353626912566500341646691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40013342658930063264788 : Int) * 353626912566500341646691 = (40013342658930063264788 : Int) * 353626912566500341646691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH5)) = q11EdgeS003G012082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 4 1 q11EdgeS003G012082F04LogH5 q11EdgeS003G012082F04LogH4 q11EdgeS003G012082F04LogH5_exact hBridge32
theorem q11EdgeS003G012082F04LogH3_exact : hsum (q11EdgeS003G012082F04LogY ^ 2) 3 3 = q11EdgeS003G012082F04LogH3 := by
  have hBridge1 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt2 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge6 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge8 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F04LogH3 = N3.frac (1285604465104058086273058721223735465104585455) (8842060131709161017524839661367791699295946933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F04LogH4 = N3.frac (40013342658930063264788) (353626912566500341646691) := rfl
  have hInt19 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353626912566500341646691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1263151447387023002503548523052541671327992419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80162609430496638721 : Int) * (40013342658930063264788 : Int) * (1263151447387023002503548523052541671327992419 : Int) = (3207573959576440538501456881599113396656148 : Int) * 3571989015823235774209 * 353626912566500341646691 := rfl
  have hBridge23 : ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH4) = N3.frac (3207573959576440538501456881599113396656148) (1263151447387023002503548523052541671327992419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1263151447387023002503548523052541671327992419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8842060131709161017524839661367791699295946933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1263151447387023002503548523052541671327992419 + (3207573959576440538501456881599113396656148 : Int) * 7) * (8842060131709161017524839661367791699295946933 : Int) = (1285604465104058086273058721223735465104585455 : Int) * 7 * 1263151447387023002503548523052541671327992419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH4)) = N3.frac (1285604465104058086273058721223735465104585455) (8842060131709161017524839661367791699295946933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8842060131709161017524839661367791699295946933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8842060131709161017524839661367791699295946933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1285604465104058086273058721223735465104585455 : Int) * 8842060131709161017524839661367791699295946933 = (1285604465104058086273058721223735465104585455 : Int) * 8842060131709161017524839661367791699295946933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH4)) = q11EdgeS003G012082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 3 2 q11EdgeS003G012082F04LogH4 q11EdgeS003G012082F04LogH3 q11EdgeS003G012082F04LogH4_exact hBridge32
theorem q11EdgeS003G012082F04LogH2_exact : hsum (q11EdgeS003G012082F04LogY ^ 2) 2 4 = q11EdgeS003G012082F04LogH2 := by
  have hBridge1 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt2 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge6 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge8 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F04LogH2 = N3.frac (32099028710804872315771081536425925006582432713502762199112066066272) (157918708338568382737975367203609877101040045330827417943020170254985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F04LogH3 = N3.frac (1285604465104058086273058721223735465104585455) (8842060131709161017524839661367791699295946933) := rfl
  have hInt19 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8842060131709161017524839661367791699295946933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31583741667713676547595073440721975420208009066165483588604034050997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80162609430496638721 : Int) * (1285604465104058086273058721223735465104585455 : Int) * (31583741667713676547595073440721975420208009066165483588604034050997 : Int) = (103057408618239153635201619140789917274884729467455722101606403055 : Int) * 3571989015823235774209 * 8842060131709161017524839661367791699295946933 := rfl
  have hBridge23 : ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH3) = N3.frac (103057408618239153635201619140789917274884729467455722101606403055) (31583741667713676547595073440721975420208009066165483588604034050997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31583741667713676547595073440721975420208009066165483588604034050997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157918708338568382737975367203609877101040045330827417943020170254985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31583741667713676547595073440721975420208009066165483588604034050997 + (103057408618239153635201619140789917274884729467455722101606403055 : Int) * 5) * (157918708338568382737975367203609877101040045330827417943020170254985 : Int) = (32099028710804872315771081536425925006582432713502762199112066066272 : Int) * 5 * 31583741667713676547595073440721975420208009066165483588604034050997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH3)) = N3.frac (32099028710804872315771081536425925006582432713502762199112066066272) (157918708338568382737975367203609877101040045330827417943020170254985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157918708338568382737975367203609877101040045330827417943020170254985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157918708338568382737975367203609877101040045330827417943020170254985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32099028710804872315771081536425925006582432713502762199112066066272 : Int) * 157918708338568382737975367203609877101040045330827417943020170254985 = (32099028710804872315771081536425925006582432713502762199112066066272 : Int) * 157918708338568382737975367203609877101040045330827417943020170254985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH3)) = q11EdgeS003G012082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 2 3 q11EdgeS003G012082F04LogH3 q11EdgeS003G012082F04LogH2 q11EdgeS003G012082F04LogH3_exact hBridge32
theorem q11EdgeS003G012082F04LogH1_exact : hsum (q11EdgeS003G012082F04LogY ^ 2) 1 5 = q11EdgeS003G012082F04LogH1 := by
  have hBridge1 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt2 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge6 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge8 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F04LogH1 = N3.frac (190601105761095713716804533799117979254308818856248828026130194022493718695085303966212067) (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F04LogH2 = N3.frac (32099028710804872315771081536425925006582432713502762199112066066272) (157918708338568382737975367203609877101040045330827417943020170254985) := rfl
  have hInt19 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157918708338568382737975367203609877101040045330827417943020170254985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80162609430496638721 : Int) * (32099028710804872315771081536425925006582432713502762199112066066272 : Int) * (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 : Int) = (2573141901642549020954453249160668602492175019018288029357491016119452995971780827318112 : Int) * 3571989015823235774209 * 157918708338568382737975367203609877101040045330827417943020170254985 := rfl
  have hBridge23 : ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH2) = N3.frac (2573141901642549020954453249160668602492175019018288029357491016119452995971780827318112) (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 + (2573141901642549020954453249160668602492175019018288029357491016119452995971780827318112 : Int) * 3) * (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 : Int) = (190601105761095713716804533799117979254308818856248828026130194022493718695085303966212067 : Int) * 3 * 564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH2)) = N3.frac (190601105761095713716804533799117979254308818856248828026130194022493718695085303966212067) (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (190601105761095713716804533799117979254308818856248828026130194022493718695085303966212067 : Int) * 564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 = (190601105761095713716804533799117979254308818856248828026130194022493718695085303966212067 : Int) * 564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH2)) = q11EdgeS003G012082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 1 4 q11EdgeS003G012082F04LogH2 q11EdgeS003G012082F04LogH1 q11EdgeS003G012082F04LogH2_exact hBridge32
theorem q11EdgeS003G012082F04LogH0_exact : hsum (q11EdgeS003G012082F04LogY ^ 2) 0 6 = q11EdgeS003G012082F04LogH0 := by
  have hBridge1 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt2 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge6 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge8 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F04LogH0 = N3.frac (2030180546718872662280936976316638822923838977866031260919423868968429936590846046732762909926221645251294666092) (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F04LogH1 = N3.frac (190601105761095713716804533799117979254308818856248828026130194022493718695085303966212067) (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865) := rfl
  have hInt19 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80162609430496638721 : Int) * (190601105761095713716804533799117979254308818856248828026130194022493718695085303966212067 : Int) * (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 : Int) = (15279081998147498476913671777410824609326995714723058581489700678563930860521225608059548797821667598169646307 : Int) * 3571989015823235774209 * 564083891578359494087550241649871931955449931511691619990318109019122797097340569416681865 := rfl
  have hBridge23 : ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH1) = N3.frac (15279081998147498476913671777410824609326995714723058581489700678563930860521225608059548797821667598169646307) (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 + (15279081998147498476913671777410824609326995714723058581489700678563930860521225608059548797821667598169646307 : Int) * 1) * (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 : Int) = (2030180546718872662280936976316638822923838977866031260919423868968429936590846046732762909926221645251294666092 : Int) * 1 * 2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH1)) = N3.frac (2030180546718872662280936976316638822923838977866031260919423868968429936590846046732762909926221645251294666092) (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2030180546718872662280936976316638822923838977866031260919423868968429936590846046732762909926221645251294666092 : Int) * 2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 = (2030180546718872662280936976316638822923838977866031260919423868968429936590846046732762909926221645251294666092 : Int) * 2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082F04LogY ^ 2) * q11EdgeS003G012082F04LogH1)) = q11EdgeS003G012082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 0 5 q11EdgeS003G012082F04LogH1 q11EdgeS003G012082F04LogH0 q11EdgeS003G012082F04LogH1_exact hBridge32
theorem q11EdgeS003G012082F04LogP0_exact : (q11EdgeS003G012082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082F04LogP0 := by
  have hBridge1 : q11EdgeS003G012082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082F04LogP1_exact : (q11EdgeS003G012082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082F04LogP1 := by
  have hBridge1 : q11EdgeS003G012082F04LogP1 = N3.frac (80162609430496638721) (3571989015823235774209) := rfl
  have hBridge2 : q11EdgeS003G012082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt4 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge8 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge10 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80162609430496638721 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 1 * 3571989015823235774209 := rfl
  have hBridge15 : (q11EdgeS003G012082F04LogP0 * (q11EdgeS003G012082F04LogY ^ 2)) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80162609430496638721 : Int) * 3571989015823235774209 = (80162609430496638721 : Int) * 3571989015823235774209 := rfl
  have hBridge19 : (q11EdgeS003G012082F04LogP0 * (q11EdgeS003G012082F04LogY ^ 2)) = q11EdgeS003G012082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 0 q11EdgeS003G012082F04LogP0 q11EdgeS003G012082F04LogP1 q11EdgeS003G012082F04LogP0_exact hBridge19
theorem q11EdgeS003G012082F04LogP2_exact : (q11EdgeS003G012082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082F04LogP2 := by
  have hBridge1 : q11EdgeS003G012082F04LogP2 = N3.frac (6426043950706348636538922128079196515841) (12759105529161848510136853768207491629575681) := rfl
  have hBridge2 : q11EdgeS003G012082F04LogP1 = N3.frac (80162609430496638721) (3571989015823235774209) := rfl
  have hBridge3 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt4 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge8 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge10 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge9.trans hBridge8
  have hInt11 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12759105529161848510136853768207491629575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80162609430496638721 : Int) * (80162609430496638721 : Int) * (12759105529161848510136853768207491629575681 : Int) = (6426043950706348636538922128079196515841 : Int) * 3571989015823235774209 * 3571989015823235774209 := rfl
  have hBridge15 : (q11EdgeS003G012082F04LogP1 * (q11EdgeS003G012082F04LogY ^ 2)) = N3.frac (6426043950706348636538922128079196515841) (12759105529161848510136853768207491629575681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12759105529161848510136853768207491629575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12759105529161848510136853768207491629575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6426043950706348636538922128079196515841 : Int) * 12759105529161848510136853768207491629575681 = (6426043950706348636538922128079196515841 : Int) * 12759105529161848510136853768207491629575681 := rfl
  have hBridge19 : (q11EdgeS003G012082F04LogP1 * (q11EdgeS003G012082F04LogY ^ 2)) = q11EdgeS003G012082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 1 q11EdgeS003G012082F04LogP1 q11EdgeS003G012082F04LogP2 q11EdgeS003G012082F04LogP1_exact hBridge19
theorem q11EdgeS003G012082F04LogP3_exact : (q11EdgeS003G012082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082F04LogP3 := by
  have hBridge1 : q11EdgeS003G012082F04LogP3 = N3.frac (515128451403678620621051229579827850559986741324964930479361) (45575384801895637153816844791806602337962495044971837790193411329) := rfl
  have hBridge2 : q11EdgeS003G012082F04LogP2 = N3.frac (6426043950706348636538922128079196515841) (12759105529161848510136853768207491629575681) := rfl
  have hBridge3 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt4 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge8 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge10 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge9.trans hBridge8
  have hInt11 : (12759105529161848510136853768207491629575681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45575384801895637153816844791806602337962495044971837790193411329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6426043950706348636538922128079196515841 : Int) * (80162609430496638721 : Int) * (45575384801895637153816844791806602337962495044971837790193411329 : Int) = (515128451403678620621051229579827850559986741324964930479361 : Int) * 12759105529161848510136853768207491629575681 * 3571989015823235774209 := rfl
  have hBridge15 : (q11EdgeS003G012082F04LogP2 * (q11EdgeS003G012082F04LogY ^ 2)) = N3.frac (515128451403678620621051229579827850559986741324964930479361) (45575384801895637153816844791806602337962495044971837790193411329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45575384801895637153816844791806602337962495044971837790193411329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45575384801895637153816844791806602337962495044971837790193411329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (515128451403678620621051229579827850559986741324964930479361 : Int) * 45575384801895637153816844791806602337962495044971837790193411329 = (515128451403678620621051229579827850559986741324964930479361 : Int) * 45575384801895637153816844791806602337962495044971837790193411329 := rfl
  have hBridge19 : (q11EdgeS003G012082F04LogP2 * (q11EdgeS003G012082F04LogY ^ 2)) = q11EdgeS003G012082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 2 q11EdgeS003G012082F04LogP2 q11EdgeS003G012082F04LogP3 q11EdgeS003G012082F04LogP2_exact hBridge19
theorem q11EdgeS003G012082F04LogP4_exact : (q11EdgeS003G012082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082F04LogP4 := by
  have hBridge1 : q11EdgeS003G012082F04LogP4 = N3.frac (41294040856409657265342307357669286099410627001913895379452706947417353763937281) (162794773904288454282121281861434900997243847478121679650885457148375987618280106613761) := rfl
  have hBridge2 : q11EdgeS003G012082F04LogP3 = N3.frac (515128451403678620621051229579827850559986741324964930479361) (45575384801895637153816844791806602337962495044971837790193411329) := rfl
  have hBridge3 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt4 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge8 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge10 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge9.trans hBridge8
  have hInt11 : (45575384801895637153816844791806602337962495044971837790193411329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162794773904288454282121281861434900997243847478121679650885457148375987618280106613761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515128451403678620621051229579827850559986741324964930479361 : Int) * (80162609430496638721 : Int) * (162794773904288454282121281861434900997243847478121679650885457148375987618280106613761 : Int) = (41294040856409657265342307357669286099410627001913895379452706947417353763937281 : Int) * 45575384801895637153816844791806602337962495044971837790193411329 * 3571989015823235774209 := rfl
  have hBridge15 : (q11EdgeS003G012082F04LogP3 * (q11EdgeS003G012082F04LogY ^ 2)) = N3.frac (41294040856409657265342307357669286099410627001913895379452706947417353763937281) (162794773904288454282121281861434900997243847478121679650885457148375987618280106613761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162794773904288454282121281861434900997243847478121679650885457148375987618280106613761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162794773904288454282121281861434900997243847478121679650885457148375987618280106613761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41294040856409657265342307357669286099410627001913895379452706947417353763937281 : Int) * 162794773904288454282121281861434900997243847478121679650885457148375987618280106613761 = (41294040856409657265342307357669286099410627001913895379452706947417353763937281 : Int) * 162794773904288454282121281861434900997243847478121679650885457148375987618280106613761 := rfl
  have hBridge19 : (q11EdgeS003G012082F04LogP3 * (q11EdgeS003G012082F04LogY ^ 2)) = q11EdgeS003G012082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 3 q11EdgeS003G012082F04LogP3 q11EdgeS003G012082F04LogP4 q11EdgeS003G012082F04LogP3_exact hBridge19
theorem q11EdgeS003G012082F04LogP5_exact : (q11EdgeS003G012082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082F04LogP5 := by
  have hBridge1 : q11EdgeS003G012082F04LogP5 = N3.frac (3310238068979338287077646296804166257847284009335229830440987575735444079040997844645686177160057601) (581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049) := rfl
  have hBridge2 : q11EdgeS003G012082F04LogP4 = N3.frac (41294040856409657265342307357669286099410627001913895379452706947417353763937281) (162794773904288454282121281861434900997243847478121679650885457148375987618280106613761) := rfl
  have hBridge3 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt4 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge8 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge10 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge9.trans hBridge8
  have hInt11 : (162794773904288454282121281861434900997243847478121679650885457148375987618280106613761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41294040856409657265342307357669286099410627001913895379452706947417353763937281 : Int) * (80162609430496638721 : Int) * (581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049 : Int) = (3310238068979338287077646296804166257847284009335229830440987575735444079040997844645686177160057601 : Int) * 162794773904288454282121281861434900997243847478121679650885457148375987618280106613761 * 3571989015823235774209 := rfl
  have hBridge15 : (q11EdgeS003G012082F04LogP4 * (q11EdgeS003G012082F04LogY ^ 2)) = N3.frac (3310238068979338287077646296804166257847284009335229830440987575735444079040997844645686177160057601) (581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3310238068979338287077646296804166257847284009335229830440987575735444079040997844645686177160057601 : Int) * 581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049 = (3310238068979338287077646296804166257847284009335229830440987575735444079040997844645686177160057601 : Int) * 581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049 := rfl
  have hBridge19 : (q11EdgeS003G012082F04LogP4 * (q11EdgeS003G012082F04LogY ^ 2)) = q11EdgeS003G012082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 4 q11EdgeS003G012082F04LogP4 q11EdgeS003G012082F04LogP5 q11EdgeS003G012082F04LogP4_exact hBridge19
theorem q11EdgeS003G012082F04LogP6_exact : (q11EdgeS003G012082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082F04LogP6 := by
  have hBridge1 : q11EdgeS003G012082F04LogP6 = N3.frac (265357321445552086247633984516718810009131708144393134180646012300394207651359700759585901830160074346457927849246968321) (2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241) := rfl
  have hBridge2 : q11EdgeS003G012082F04LogP5 = N3.frac (3310238068979338287077646296804166257847284009335229830440987575735444079040997844645686177160057601) (581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049) := rfl
  have hBridge3 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hInt4 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge8 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge10 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge9.trans hBridge8
  have hInt11 : (581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3310238068979338287077646296804166257847284009335229830440987575735444079040997844645686177160057601 : Int) * (80162609430496638721 : Int) * (2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241 : Int) = (265357321445552086247633984516718810009131708144393134180646012300394207651359700759585901830160074346457927849246968321 : Int) * 581501144219545501819342945032966233279801437850305397500125301093756423010194753571342961364617598168290049 * 3571989015823235774209 := rfl
  have hBridge15 : (q11EdgeS003G012082F04LogP5 * (q11EdgeS003G012082F04LogY ^ 2)) = N3.frac (265357321445552086247633984516718810009131708144393134180646012300394207651359700759585901830160074346457927849246968321) (2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (265357321445552086247633984516718810009131708144393134180646012300394207651359700759585901830160074346457927849246968321 : Int) * 2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241 = (265357321445552086247633984516718810009131708144393134180646012300394207651359700759585901830160074346457927849246968321 : Int) * 2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241 := rfl
  have hBridge19 : (q11EdgeS003G012082F04LogP5 * (q11EdgeS003G012082F04LogY ^ 2)) = q11EdgeS003G012082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04LogY ^ 2) 5 q11EdgeS003G012082F04LogP5 q11EdgeS003G012082F04LogP6 q11EdgeS003G012082F04LogP5_exact hBridge19
def q11EdgeS003G012082F04LogPositive : QI := ⟨((4240814106233 : Rat) / 1099511627776), ((2120407053161 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082F04LogPositive_exact : logPos q11EdgeS003G012082F04LogArgument q11EdgeS003G012082F04LogK = q11EdgeS003G012082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082F04LogArgument q11EdgeS003G012082F04LogK q11EdgeS003G012082F04LogDown q11EdgeS003G012082F04LogUp q11EdgeS003G012082F04LogY q11EdgeS003G012082F04LogH0 q11EdgeS003G012082F04LogP6 q11EdgeS003G012082F04LogPositive
    q11EdgeS003G012082F04LogDown_exact q11EdgeS003G012082F04LogUp_exact q11EdgeS003G012082F04LogY_exact q11EdgeS003G012082F04LogH0_exact q11EdgeS003G012082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F04LogDown = N3.frac (25406380929) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G012082F04LogUp = N3.frac (813004189729) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082F04LogY = N3.frac (-8953357439) (59766119297) := rfl
  have hBridge7 : q11EdgeS003G012082F04LogH0 = N3.frac (2030180546718872662280936976316638822923838977866031260919423868968429936590846046732762909926221645251294666092) (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785) := rfl
  have hBridge8 : q11EdgeS003G012082F04LogP6 = N3.frac (265357321445552086247633984516718810009131708144393134180646012300394207651359700759585901830160074346457927849246968321) (2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (25406380929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25406380928 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (59766119297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59766119296 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8953357439 : Int) * 1 < (0 : Int) * 59766119297 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8953357438 rfl
  have hBridge16 : q11EdgeS003G012082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G012082F04LogY) = N3.frac (8953357439) (59766119297) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8953357439) (59766119297))
  have hInt18 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8953357439 : Int) * (2030180546718872662280936976316638822923838977866031260919423868968429936590846046732762909926221645251294666092 : Int) * (120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145 : Int) = (-18176932100478505592526761784794745024701357442914987335359473676822653428925949751818524444611223508673498123035829258388 : Int) * 59766119297 * 2014901464720725163804023304539227998314511982151308202337934168289866005730324821124703361128399977653125019785 := rfl
  have hBridge22 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogH0) = N3.frac (-18176932100478505592526761784794745024701357442914987335359473676822653428925949751818524444611223508673498123035829258388) (120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18176932100478505592526761784794745024701357442914987335359473676822653428925949751818524444611223508673498123035829258388 : Int) * (120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145 : Int) = (-36353864200957011185053523569589490049402714885829974670718947353645306857851899503637048889222447017346996246071658516776 : Int) * 1 * 120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogH0)) = N3.frac (-36353864200957011185053523569589490049402714885829974670718947353645306857851899503637048889222447017346996246071658516776) (120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124141144710360472243278956226243975138061411127597879680731274976674942232855844837650719280016774762122693340154599256192865024088715912577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8953357439 : Int) * (265357321445552086247633984516718810009131708144393134180646012300394207651359700759585901830160074346457927849246968321 : Int) * (124141144710360472243278956226243975138061411127597879680731274976674942232855844837650719280016774762122693340154599256192865024088715912577 : Int) = (2375838947957648004867223331421975177466487037045379154056812144055419981707812095260652384710587416210652151609580614365022689919 : Int) * 59766119297 * 2077115699840859825456352420435854405547274245464347932276143597188572573498536696160333257048157960847679919929110053762185546241 := rfl
  have hBridge32 : ((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) = N3.frac (2375838947957648004867223331421975177466487037045379154056812144055419981707812095260652384710587416210652151609580614365022689919) (124141144710360472243278956226243975138061411127597879680731274976674942232855844837650719280016774762122693340154599256192865024088715912577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (59766119297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8953357439 : Int) * (-8953357439 : Int) * (3571989015823235774209 : Int) = (80162609430496638721 : Int) * 59766119297 * 59766119297 := rfl
  have hBridge37 : (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) = N3.frac (80162609430496638721) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G012082F04LogY ^ 2) = (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogY) := pow_two q11EdgeS003G012082F04LogY
  have hBridge39 : (q11EdgeS003G012082F04LogY ^ 2) = N3.frac (80162609430496638721) (3571989015823235774209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3571989015823235774209 - (80162609430496638721 : Int) * 1) * (3571989015823235774209 : Int) = (3491826406392739135488 : Int) * 1 * 3571989015823235774209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2)) = N3.frac (3491826406392739135488) (3571989015823235774209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (124141144710360472243278956226243975138061411127597879680731274976674942232855844837650719280016774762122693340154599256192865024088715912577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3571989015823235774209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (121355168030816323465551539324135162396492494740559237955968995337238920714861764497829766435869057555920631795786961737663562248529970724864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3491826406392739135488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2375838947957648004867223331421975177466487037045379154056812144055419981707812095260652384710587416210652151609580614365022689919 : Int) * 3571989015823235774209 * (121355168030816323465551539324135162396492494740559237955968995337238920714861764497829766435869057555920631795786961737663562248529970724864 : Int) = (2375838947957648004867223331421975177466487037045379154056812144055419981707812095260652384710587416210652151609580614365022689919 : Int) * 124141144710360472243278956226243975138061411127597879680731274976674942232855844837650719280016774762122693340154599256192865024088715912577 * (3491826406392739135488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) / ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2))) = N3.frac (2375838947957648004867223331421975177466487037045379154056812144055419981707812095260652384710587416210652151609580614365022689919) (121355168030816323465551539324135162396492494740559237955968995337238920714861764497829766435869057555920631795786961737663562248529970724864) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (121355168030816323465551539324135162396492494740559237955968995337238920714861764497829766435869057555920631795786961737663562248529970724864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (60677584015408161732775769662067581198246247370279618977984497668619460357430882248914883217934528777960315897893480868831781124264985362432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2375838947957648004867223331421975177466487037045379154056812144055419981707812095260652384710587416210652151609580614365022689919 : Int) * (60677584015408161732775769662067581198246247370279618977984497668619460357430882248914883217934528777960315897893480868831781124264985362432 : Int) = (2375838947957648004867223331421975177466487037045379154056812144055419981707812095260652384710587416210652151609580614365022689919 : Int) * 1 * 121355168030816323465551539324135162396492494740559237955968995337238920714861764497829766435869057555920631795786961737663562248529970724864 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) / ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2)))) = N3.frac (2375838947957648004867223331421975177466487037045379154056812144055419981707812095260652384710587416210652151609580614365022689919) (60677584015408161732775769662067581198246247370279618977984497668619460357430882248914883217934528777960315897893480868831781124264985362432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G012082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G012082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G012082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G012082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((813004189729 : Int) * 34359738368 - (25406380929 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS003G012082F04LogUp - q11EdgeS003G012082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (813004189728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (25406380929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (813004189728 : Int) = (1 : Int) * 1099511627776 * (25406380929 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G012082F04LogUp - q11EdgeS003G012082F04LogDown) / q11EdgeS003G012082F04LogDown) = N3.frac (1) (813004189728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (60677584015408161732775769662067581198246247370279618977984497668619460357430882248914883217934528777960315897893480868831781124264985362432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-36353864200957011185053523569589490049402714885829974670718947353645306857851899503637048889222447017346996246071658516776 : Int) * 60677584015408161732775769662067581198246247370279618977984497668619460357430882248914883217934528777960315897893480868831781124264985362432 - (2375838947957648004867223331421975177466487037045379154056812144055419981707812095260652384710587416210652151609580614365022689919 : Int) * 120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145) * (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 : Int) = (-21156897167963655205680959212072680809176956745887722767212177630855217975602709136339085147875550203605561145545408972123898154430427637680893 : Int) * 120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145 * 60677584015408161732775769662067581198246247370279618977984497668619460357430882248914883217934528777960315897893480868831781124264985362432 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) / ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2))))) = N3.frac (-21156897167963655205680959212072680809176956745887722767212177630855217975602709136339085147875550203605561145545408972123898154430427637680893) (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G012082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-21156897167963655205680959212072680809176956745887722767212177630855217975602709136339085147875550203605561145545408972123898154430427637680893 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960) * (6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000 : Int) = (25778625686309728202561414877984188798839542022591608463695626350875822232175470174388887702238700591814581730688227872535291575826426057860224147203056101267 : Int) * 70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) / ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2))))) + ((q11EdgeS003G012082F04LogK : Rat) * L2.lo)) = N3.frac (25778625686309728202561414877984188798839542022591608463695626350875822232175470174388887702238700591814581730688227872535291575826426057860224147203056101267) (6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60677584015408161732775769662067581198246247370279618977984497668619460357430882248914883217934528777960315897893480868831781124264985362432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-36353864200957011185053523569589490049402714885829974670718947353645306857851899503637048889222447017346996246071658516776 : Int) * 60677584015408161732775769662067581198246247370279618977984497668619460357430882248914883217934528777960315897893480868831781124264985362432 + (2375838947957648004867223331421975177466487037045379154056812144055419981707812095260652384710587416210652151609580614365022689919 : Int) * 120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145) * (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 : Int) = (-21156897162475467235898792320829394913592194085940137711637351784983981922834688978594039207823443194924104214098802501905766935247225223968003 : Int) * 120422841312198896928261123147659662163547638051591020725543587810544606174623478869899206794936825599148804017325795291145 * 60677584015408161732775769662067581198246247370279618977984497668619460357430882248914883217934528777960315897893480868831781124264985362432 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) / ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2))))) = N3.frac (-21156897162475467235898792320829394913592194085940137711637351784983981922834688978594039207823443194924104214098802501905766935247225223968003) (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (813004189728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21156897162475467235898792320829394913592194085940137711637351784983981922834688978594039207823443194924104214098802501905766935247225223968003 : Int) * 813004189728 + (1 : Int) * 70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960) * (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 : Int) = (-21156897162389265208377576989470368849914289614618330093509080352520070605923223424015837956680115839590671773376402548790445650555115461735683 : Int) * 70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 * 813004189728 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) / ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2))))) + ((q11EdgeS003G012082F04LogUp - q11EdgeS003G012082F04LogDown) / q11EdgeS003G012082F04LogDown)) = N3.frac (-21156897162389265208377576989470368849914289614618330093509080352520070605923223424015837956680115839590671773376402548790445650555115461735683) (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G012082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-21156897162389265208377576989470368849914289614618330093509080352520070605923223424015837956680115839590671773376402548790445650555115461735683 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960) * (6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000 : Int) = (25778625686841343459607530551033075147570659577735682046479033921963772474141423837372474972162142514765313915371960163543737076490919046290839976975161923693 : Int) * 70082609537796426801356013959688056283974415712672959919572094807255476712832668997496690116714380738544164862066970403500707198526058093608960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) / ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2))))) + ((q11EdgeS003G012082F04LogUp - q11EdgeS003G012082F04LogDown) / q11EdgeS003G012082F04LogDown)) + ((q11EdgeS003G012082F04LogK : Rat) * L2.hi)) = N3.frac (25778625686841343459607530551033075147570659577735682046479033921963772474141423837372474972162142514765313915371960163543737076490919046290839976975161923693) (6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4240814106233 : Int) * 6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000 ≤ (25778625686309728202561414877984188798839542022591608463695626350875822232175470174388887702238700591814581730688227872535291575826426057860224147203056101267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5986782562203517256183568023067560757265632727676133594144661568361225931689516152620222855546232295693996620096819569794544907236332407453651505927465992192 rfl
  have hInt115 : (25778625686309728202561414877984188798839542022591608463695626350875822232175470174388887702238700591814581730688227872535291575826426057860224147203056101267 : Int) * 1099511627776 < ((4240814106233 : Int)+1) * 6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696815912088897103992138264286723174845574825488630802482010681171042278991699991702810488409225462116993223468832362302003859712945288546348494072534007807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) / ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2))))) + ((q11EdgeS003G012082F04LogK : Rat) * L2.lo))) = N3.frac (4240814106233) 1099511627776 := root129_rdn_cert (4240814106233 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4240814106322 : Int)-1) * 6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000 < (25778625686841343459607530551033075147570659577735682046479033921963772474141423837372474972162142514765313915371960163543737076490919046290839976975161923693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2347273449802350732688256853266829931549155254881614021952109412800401751016251377468804191625067040970037420029090544298228770785041786294647440865931296767 rfl
  have hInt119 : (25778625686841343459607530551033075147570659577735682046479033921963772474141423837372474972162142514765313915371960163543737076490919046290839976975161923693 : Int) * 1099511627776 ≤ (4240814106322 : Int) * 6683598474292414360175706287354283932111207553164764396626672249532268210681216144323033343955457757810989843565651932096548766949277696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4336325024490063627487449434087454000562052298283150374674562836731866459664964766854229152330390716840952423536561387798319996164235909705352559134068703232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) / ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2))))) + ((q11EdgeS003G012082F04LogUp - q11EdgeS003G012082F04LogDown) / q11EdgeS003G012082F04LogDown)) + ((q11EdgeS003G012082F04LogK : Rat) * L2.hi))) = N3.frac (4240814106322) 1099511627776 := root129_rup_cert (4240814106322 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G012082F04LogPositive.lo = N3.frac (4240814106233) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G012082F04LogPositive.hi = N3.frac (2120407053161) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4240814106233 : Int) * 1099511627776 = (4240814106233 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) / ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2))))) + ((q11EdgeS003G012082F04LogK : Rat) * L2.lo))) = q11EdgeS003G012082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4240814106322 : Int) * 549755813888 = (2120407053161 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G012082F04LogY * q11EdgeS003G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082F04LogY) * q11EdgeS003G012082F04LogP6) / ((1 : Rat) - (q11EdgeS003G012082F04LogY ^ 2))))) + ((q11EdgeS003G012082F04LogUp - q11EdgeS003G012082F04LogDown) / q11EdgeS003G012082F04LogDown)) + ((q11EdgeS003G012082F04LogK : Rat) * L2.hi))) = q11EdgeS003G012082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G012082F04LogValue : QI := ⟨((4240814106233 : Rat) / 1099511627776), ((2120407053161 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082F04LogValue_exact : logI q11EdgeS003G012082F04LogArgument = q11EdgeS003G012082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082F04LogArgument q11EdgeS003G012082F04LogK q11EdgeS003G012082F04LogPositive q11EdgeS003G012082F04LogValue q11EdgeS003G012082F04LogK_exact q11EdgeS003G012082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F04LogArgument = N3.frac (1213186543862183299944381523282365915741526841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (1213186543862183299944381523282365915741526841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1213186543862183299944381523282365915741526840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082F04LogPositive.lo = N3.frac (4240814106233) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G012082F04LogPositive.hi = N3.frac (2120407053161) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G012082F04LogValue.lo = N3.frac (4240814106233) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G012082F04LogValue.hi = N3.frac (2120407053161) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4240814106233 : Int) * 1099511627776 = (4240814106233 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G012082F04LogPositive.lo = q11EdgeS003G012082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2120407053161 : Int) * 549755813888 = (2120407053161 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G012082F04LogPositive.hi = q11EdgeS003G012082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082F04AtanMagnitude : Rat := ((34807021163246413259221 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082F04AtanReduced : Rat := ((1287564213350000000000 : Rat) / 34807021163246413259221)
def q11EdgeS003G012082F04AtanRatio : Rat := ((1287564213350000000000 : Rat) / 34807021163246413259221)
def q11EdgeS003G012082F04AtanDown : Rat := ((40672593539 : Rat) / 1099511627776)
def q11EdgeS003G012082F04AtanUp : Rat := ((10168148385 : Rat) / 274877906944)
def q11EdgeS003G012082F04AtanIndex : Nat := 0
theorem q11EdgeS003G012082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082F04AtanArgument = q11EdgeS003G012082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082F04AtanArgument = N3.frac (34807021163246413259221) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (34807021163246413259221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34807021163246413259221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082F04AtanMagnitude = N3.frac (34807021163246413259221) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34807021163246413259221 : Int) * 1287564213350000000000 = (34807021163246413259221 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082F04AtanArgument = q11EdgeS003G012082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082F04AtanMagnitude = q11EdgeS003G012082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G012082F04AtanMagnitude = N3.frac (34807021163246413259221) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (34807021163246413259221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33519456949896413259220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34807021163246413259221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34807021163246413259221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (34807021163246413259221 : Int) = (1287564213350000000000 : Int) * 1 * (34807021163246413259221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082F04AtanMagnitude) = N3.frac (1287564213350000000000) (34807021163246413259221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082F04AtanReduced = N3.frac (1287564213350000000000) (34807021163246413259221) := rfl
  have hInt14 : (34807021163246413259221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34807021163246413259221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 34807021163246413259221 = (1287564213350000000000 : Int) * 34807021163246413259221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082F04AtanMagnitude) = q11EdgeS003G012082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082F04AtanIndex_exact : atIdx q11EdgeS003G012082F04AtanReduced = q11EdgeS003G012082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G012082F04AtanReduced = N3.frac (1287564213350000000000) (34807021163246413259221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34807021163246413259221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34807021163246413259220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1287564213350000000000 : Int) * 8 < (1 : Int) * 34807021163246413259221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24506507456446413259220 rfl
  have hBridge13 : q11EdgeS003G012082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G012082F04AtanIndex]
theorem q11EdgeS003G012082F04AtanRatio_exact : (q11EdgeS003G012082F04AtanReduced - (q11EdgeS003G012082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082F04AtanReduced * ((q11EdgeS003G012082F04AtanIndex : Rat) / 4)) = q11EdgeS003G012082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G012082F04AtanReduced = N3.frac (1287564213350000000000) (34807021163246413259221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G012082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G012082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G012082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34807021163246413259221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34807021163246413259221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 1 - (0 : Int) * 34807021163246413259221) * (34807021163246413259221 : Int) = (1287564213350000000000 : Int) * 34807021163246413259221 * 1 := rfl
  have hBridge16 : (q11EdgeS003G012082F04AtanReduced - ((q11EdgeS003G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1287564213350000000000) (34807021163246413259221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34807021163246413259221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34807021163246413259221 * 1 := rfl
  have hBridge22 : (q11EdgeS003G012082F04AtanReduced * ((q11EdgeS003G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082F04AtanReduced * ((q11EdgeS003G012082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34807021163246413259221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34807021163246413259221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1287564213350000000000 : Int) * 1 * (34807021163246413259221 : Int) = (1287564213350000000000 : Int) * 34807021163246413259221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082F04AtanReduced - ((q11EdgeS003G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082F04AtanReduced * ((q11EdgeS003G012082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1287564213350000000000) (34807021163246413259221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082F04AtanRatio = N3.frac (1287564213350000000000) (34807021163246413259221) := rfl
  have hInt35 : (34807021163246413259221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34807021163246413259221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1287564213350000000000 : Int) * 34807021163246413259221 = (1287564213350000000000 : Int) * 34807021163246413259221 := rfl
  have hBridge38 : ((q11EdgeS003G012082F04AtanReduced - ((q11EdgeS003G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082F04AtanReduced * ((q11EdgeS003G012082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082F04AtanDown_exact : rdn q11EdgeS003G012082F04AtanRatio = q11EdgeS003G012082F04AtanDown := by
  have hBridge1 : q11EdgeS003G012082F04AtanRatio = N3.frac (1287564213350000000000) (34807021163246413259221) := rfl
  have hInt2 : 0 < (34807021163246413259221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40672593539 : Int) * 34807021163246413259221 ≤ (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10491117817684023226881 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 < ((40672593539 : Int)+1) * 34807021163246413259221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24315903345562390032339 rfl
  have hBridge5 : (rdn q11EdgeS003G012082F04AtanRatio) = N3.frac (40672593539) 1099511627776 := root129_rdn_cert (40672593539 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40672593539 : Int) * 1099511627776 = (40672593539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082F04AtanRatio) = q11EdgeS003G012082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082F04AtanUp_exact : rup q11EdgeS003G012082F04AtanRatio = q11EdgeS003G012082F04AtanUp := by
  have hBridge1 : q11EdgeS003G012082F04AtanRatio = N3.frac (1287564213350000000000) (34807021163246413259221) := rfl
  have hInt2 : 0 < (34807021163246413259221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40672593540 : Int)-1) * 34807021163246413259221 < (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10491117817684023226880 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 ≤ (40672593540 : Int) * 34807021163246413259221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24315903345562390032340 rfl
  have hBridge5 : (rup q11EdgeS003G012082F04AtanRatio) = N3.frac (40672593540) 1099511627776 := root129_rup_cert (40672593540 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082F04AtanUp = N3.frac (10168148385) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40672593540 : Int) * 274877906944 = (10168148385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082F04AtanRatio) = q11EdgeS003G012082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082F04AtanH0 : Rat := ((8943418008373202762338868705966603094902622749406573246453203181520397826310783582630970417346776176046487120684971921890573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G012082F04AtanH1 : Rat := ((2465041486979638648166903185268020760840206210107565245735696529658198487691246772354925035822931227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G012082F04AtanH2 : Rat := ((1223229524934202540783722305237078505762335098432737975245144363030122141693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G012082F04AtanH3 : Rat := ((144534843935348417346955832290538962972397206328815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G012082F04AtanH4 : Rat := ((13283295676974222580867247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G012082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082F04AtanP1 : Rat := ((1654259865188704544521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G012082F04AtanP2 : Rat := ((2736575701574150933724001304452878071119441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G012082F04AtanP3 : Rat := ((4527007351164739482424676519819736501273897073053608158493132761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G012082F04AtanP4 : Rat := ((7488846570446056389200776115212240996296276105592685853468964594802993460370888152481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G012082F04AtanP5 : Rat := ((12388498318044985613245339364971040596921364966890254275421302637016480775020802489719948587607162301106601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G012082F04AtanP6 : Rat := ((20493795557499590896900030915111638976265588223941047638404748597272277289159699297856439646464470664333641948176508395971483121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G012082F04AtanH6_exact : hsum (-q11EdgeS003G012082F04AtanDown ^ 2) 6 0 = q11EdgeS003G012082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge8 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (-1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082F04AtanH5_exact : hsum (-q11EdgeS003G012082F04AtanDown ^ 2) 5 1 = q11EdgeS003G012082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge8 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (-1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1654259865188704544521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH6)) = q11EdgeS003G012082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F04AtanDown ^ 2) 5 0 q11EdgeS003G012082F04AtanH6 q11EdgeS003G012082F04AtanH5 q11EdgeS003G012082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1e2f901d16d1d548 : q11EdgeS003G012082F04AtanH4 = N3.frac (13283295676974222580867247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanH4_exact : hsum (-q11EdgeS003G012082F04AtanDown ^ 2) 4 2 = q11EdgeS003G012082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge8 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (-1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F04AtanH4 = N3.frac (13283295676974222580867247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e2f901d16d1d548
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1654259865188704544521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1654259865188704544521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH5) = N3.frac (-1654259865188704544521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1654259865188704544521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283295676974222580867247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH5)) = N3.frac (13283295676974222580867247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283295676974222580867247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283295676974222580867247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH5)) = q11EdgeS003G012082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F04AtanDown ^ 2) 4 1 q11EdgeS003G012082F04AtanH5 q11EdgeS003G012082F04AtanH4 q11EdgeS003G012082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dae9069e74931bb3 : q11EdgeS003G012082F04AtanH3 = N3.frac (144534843935348417346955832290538962972397206328815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanH3_exact : hsum (-q11EdgeS003G012082F04AtanDown ^ 2) 3 3 = q11EdgeS003G012082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge8 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (-1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F04AtanH3 = N3.frac (144534843935348417346955832290538962972397206328815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dae9069e74931bb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F04AtanH4 = N3.frac (13283295676974222580867247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e2f901d16d1d548
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1654259865188704544521 : Int) * (13283295676974222580867247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-21974022915853079315566592624722281934302203687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH4) = N3.frac (-21974022915853079315566592624722281934302203687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-21974022915853079315566592624722281934302203687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144534843935348417346955832290538962972397206328815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH4)) = N3.frac (144534843935348417346955832290538962972397206328815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144534843935348417346955832290538962972397206328815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144534843935348417346955832290538962972397206328815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH4)) = q11EdgeS003G012082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F04AtanDown ^ 2) 3 2 q11EdgeS003G012082F04AtanH4 q11EdgeS003G012082F04AtanH3 q11EdgeS003G012082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_017b06fd23c0140c : q11EdgeS003G012082F04AtanH2 = N3.frac (1223229524934202540783722305237078505762335098432737975245144363030122141693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanH2_exact : hsum (-q11EdgeS003G012082F04AtanDown ^ 2) 2 4 = q11EdgeS003G012082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge8 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (-1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F04AtanH2 = N3.frac (1223229524934202540783722305237078505762335098432737975245144363030122141693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_017b06fd23c0140c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F04AtanH3 = N3.frac (144534843935348417346955832290538962972397206328815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dae9069e74931bb3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1654259865188704544521 : Int) * (144534843935348417346955832290538962972397206328815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-239098191443559923500572555552805141222248420413192546625746893132672615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH3) = N3.frac (-239098191443559923500572555552805141222248420413192546625746893132672615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-239098191443559923500572555552805141222248420413192546625746893132672615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223229524934202540783722305237078505762335098432737975245144363030122141693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH3)) = N3.frac (1223229524934202540783722305237078505762335098432737975245144363030122141693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223229524934202540783722305237078505762335098432737975245144363030122141693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223229524934202540783722305237078505762335098432737975245144363030122141693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH3)) = q11EdgeS003G012082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F04AtanDown ^ 2) 2 3 q11EdgeS003G012082F04AtanH3 q11EdgeS003G012082F04AtanH2 q11EdgeS003G012082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b3e44c432d9a3ce : q11EdgeS003G012082F04AtanH1 = N3.frac (2465041486979638648166903185268020760840206210107565245735696529658198487691246772354925035822931227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanH1_exact : hsum (-q11EdgeS003G012082F04AtanDown ^ 2) 1 5 = q11EdgeS003G012082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge8 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (-1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F04AtanH1 = N3.frac (2465041486979638648166903185268020760840206210107565245735696529658198487691246772354925035822931227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b3e44c432d9a3ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F04AtanH2 = N3.frac (1223229524934202540783722305237078505762335098432737975245144363030122141693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_017b06fd23c0140c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1654259865188704544521 : Int) * (1223229524934202540783722305237078505762335098432737975245144363030122141693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2023539509012496999346885357811931525917513214368703553136527376465295585393062921596174588814053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH2) = N3.frac (-2023539509012496999346885357811931525917513214368703553136527376465295585393062921596174588814053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2023539509012496999346885357811931525917513214368703553136527376465295585393062921596174588814053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465041486979638648166903185268020760840206210107565245735696529658198487691246772354925035822931227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH2)) = N3.frac (2465041486979638648166903185268020760840206210107565245735696529658198487691246772354925035822931227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465041486979638648166903185268020760840206210107565245735696529658198487691246772354925035822931227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465041486979638648166903185268020760840206210107565245735696529658198487691246772354925035822931227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH2)) = q11EdgeS003G012082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F04AtanDown ^ 2) 1 4 q11EdgeS003G012082F04AtanH2 q11EdgeS003G012082F04AtanH1 q11EdgeS003G012082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_82bcba803ec5fc16 : q11EdgeS003G012082F04AtanH0 = N3.frac (8943418008373202762338868705966603094902622749406573246453203181520397826310783582630970417346776176046487120684971921890573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanH0_exact : hsum (-q11EdgeS003G012082F04AtanDown ^ 2) 0 6 = q11EdgeS003G012082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge8 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (-1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F04AtanH0 = N3.frac (8943418008373202762338868705966603094902622749406573246453203181520397826310783582630970417346776176046487120684971921890573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82bcba803ec5fc16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F04AtanH1 = N3.frac (2465041486979638648166903185268020760840206210107565245735696529658198487691246772354925035822931227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b3e44c432d9a3ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1654259865188704544521 : Int) * (2465041486979638648166903185268020760840206210107565245735696529658198487691246772354925035822931227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4077819197935500818891225023833049649807822746686225505031488892946183977571156760750731768901409878917370200598142657267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH1) = N3.frac (-4077819197935500818891225023833049649807822746686225505031488892946183977571156760750731768901409878917370200598142657267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4077819197935500818891225023833049649807822746686225505031488892946183977571156760750731768901409878917370200598142657267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943418008373202762338868705966603094902622749406573246453203181520397826310783582630970417346776176046487120684971921890573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH1)) = N3.frac (8943418008373202762338868705966603094902622749406573246453203181520397826310783582630970417346776176046487120684971921890573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943418008373202762338868705966603094902622749406573246453203181520397826310783582630970417346776176046487120684971921890573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943418008373202762338868705966603094902622749406573246453203181520397826310783582630970417346776176046487120684971921890573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082F04AtanDown ^ 2)) * q11EdgeS003G012082F04AtanH1)) = q11EdgeS003G012082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F04AtanDown ^ 2) 0 5 q11EdgeS003G012082F04AtanH1 q11EdgeS003G012082F04AtanH0 q11EdgeS003G012082F04AtanH1_exact hBridge33
theorem q11EdgeS003G012082F04AtanP0_exact : (q11EdgeS003G012082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G012082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_de0af11fe2ab95af : q11EdgeS003G012082F04AtanP1 = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanP1_exact : (q11EdgeS003G012082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G012082F04AtanP1 = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de0af11fe2ab95af
  have hBridge2 : q11EdgeS003G012082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge10 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1654259865188704544521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F04AtanP0 * (q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1654259865188704544521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1654259865188704544521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F04AtanP0 * (q11EdgeS003G012082F04AtanDown ^ 2)) = q11EdgeS003G012082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04AtanDown ^ 2) 0 q11EdgeS003G012082F04AtanP0 q11EdgeS003G012082F04AtanP1 q11EdgeS003G012082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f04dcb7e711f9f26 : q11EdgeS003G012082F04AtanP2 = N3.frac (2736575701574150933724001304452878071119441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanP2_exact : (q11EdgeS003G012082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G012082F04AtanP2 = N3.frac (2736575701574150933724001304452878071119441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f04dcb7e711f9f26
  have hBridge2 : q11EdgeS003G012082F04AtanP1 = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de0af11fe2ab95af
  have hBridge3 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge10 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1654259865188704544521 : Int) * (1654259865188704544521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2736575701574150933724001304452878071119441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F04AtanP1 * (q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (2736575701574150933724001304452878071119441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2736575701574150933724001304452878071119441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2736575701574150933724001304452878071119441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F04AtanP1 * (q11EdgeS003G012082F04AtanDown ^ 2)) = q11EdgeS003G012082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04AtanDown ^ 2) 1 q11EdgeS003G012082F04AtanP1 q11EdgeS003G012082F04AtanP2 q11EdgeS003G012082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8b202decf2802333 : q11EdgeS003G012082F04AtanP3 = N3.frac (4527007351164739482424676519819736501273897073053608158493132761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanP3_exact : (q11EdgeS003G012082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G012082F04AtanP3 = N3.frac (4527007351164739482424676519819736501273897073053608158493132761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b202decf2802333
  have hBridge2 : q11EdgeS003G012082F04AtanP2 = N3.frac (2736575701574150933724001304452878071119441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f04dcb7e711f9f26
  have hBridge3 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge10 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2736575701574150933724001304452878071119441 : Int) * (1654259865188704544521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4527007351164739482424676519819736501273897073053608158493132761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F04AtanP2 * (q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (4527007351164739482424676519819736501273897073053608158493132761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4527007351164739482424676519819736501273897073053608158493132761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4527007351164739482424676519819736501273897073053608158493132761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F04AtanP2 * (q11EdgeS003G012082F04AtanDown ^ 2)) = q11EdgeS003G012082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04AtanDown ^ 2) 2 q11EdgeS003G012082F04AtanP2 q11EdgeS003G012082F04AtanP3 q11EdgeS003G012082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_92bb3be8984a54c3 : q11EdgeS003G012082F04AtanP4 = N3.frac (7488846570446056389200776115212240996296276105592685853468964594802993460370888152481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanP4_exact : (q11EdgeS003G012082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G012082F04AtanP4 = N3.frac (7488846570446056389200776115212240996296276105592685853468964594802993460370888152481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_92bb3be8984a54c3
  have hBridge2 : q11EdgeS003G012082F04AtanP3 = N3.frac (4527007351164739482424676519819736501273897073053608158493132761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b202decf2802333
  have hBridge3 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge10 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4527007351164739482424676519819736501273897073053608158493132761 : Int) * (1654259865188704544521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7488846570446056389200776115212240996296276105592685853468964594802993460370888152481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F04AtanP3 * (q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (7488846570446056389200776115212240996296276105592685853468964594802993460370888152481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7488846570446056389200776115212240996296276105592685853468964594802993460370888152481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7488846570446056389200776115212240996296276105592685853468964594802993460370888152481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F04AtanP3 * (q11EdgeS003G012082F04AtanDown ^ 2)) = q11EdgeS003G012082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04AtanDown ^ 2) 3 q11EdgeS003G012082F04AtanP3 q11EdgeS003G012082F04AtanP4 q11EdgeS003G012082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_603830b7a9ab5361 : q11EdgeS003G012082F04AtanP5 = N3.frac (12388498318044985613245339364971040596921364966890254275421302637016480775020802489719948587607162301106601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanP5_exact : (q11EdgeS003G012082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G012082F04AtanP5 = N3.frac (12388498318044985613245339364971040596921364966890254275421302637016480775020802489719948587607162301106601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_603830b7a9ab5361
  have hBridge2 : q11EdgeS003G012082F04AtanP4 = N3.frac (7488846570446056389200776115212240996296276105592685853468964594802993460370888152481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_92bb3be8984a54c3
  have hBridge3 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge10 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7488846570446056389200776115212240996296276105592685853468964594802993460370888152481 : Int) * (1654259865188704544521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12388498318044985613245339364971040596921364966890254275421302637016480775020802489719948587607162301106601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F04AtanP4 * (q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (12388498318044985613245339364971040596921364966890254275421302637016480775020802489719948587607162301106601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12388498318044985613245339364971040596921364966890254275421302637016480775020802489719948587607162301106601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12388498318044985613245339364971040596921364966890254275421302637016480775020802489719948587607162301106601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F04AtanP4 * (q11EdgeS003G012082F04AtanDown ^ 2)) = q11EdgeS003G012082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04AtanDown ^ 2) 4 q11EdgeS003G012082F04AtanP4 q11EdgeS003G012082F04AtanP5 q11EdgeS003G012082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0a3a79984777945f : q11EdgeS003G012082F04AtanP6 = N3.frac (20493795557499590896900030915111638976265588223941047638404748597272277289159699297856439646464470664333641948176508395971483121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanP6_exact : (q11EdgeS003G012082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G012082F04AtanP6 = N3.frac (20493795557499590896900030915111638976265588223941047638404748597272277289159699297856439646464470664333641948176508395971483121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a3a79984777945f
  have hBridge2 : q11EdgeS003G012082F04AtanP5 = N3.frac (12388498318044985613245339364971040596921364966890254275421302637016480775020802489719948587607162301106601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_603830b7a9ab5361
  have hBridge3 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40672593539 : Int) * (40672593539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1654259865188704544521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F04AtanDown ^ 2) = (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanDown) := pow_two q11EdgeS003G012082F04AtanDown
  have hBridge10 : (q11EdgeS003G012082F04AtanDown ^ 2) = N3.frac (1654259865188704544521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12388498318044985613245339364971040596921364966890254275421302637016480775020802489719948587607162301106601 : Int) * (1654259865188704544521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20493795557499590896900030915111638976265588223941047638404748597272277289159699297856439646464470664333641948176508395971483121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F04AtanP5 * (q11EdgeS003G012082F04AtanDown ^ 2)) = N3.frac (20493795557499590896900030915111638976265588223941047638404748597272277289159699297856439646464470664333641948176508395971483121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20493795557499590896900030915111638976265588223941047638404748597272277289159699297856439646464470664333641948176508395971483121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20493795557499590896900030915111638976265588223941047638404748597272277289159699297856439646464470664333641948176508395971483121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F04AtanP5 * (q11EdgeS003G012082F04AtanDown ^ 2)) = q11EdgeS003G012082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F04AtanDown ^ 2) 5 q11EdgeS003G012082F04AtanP5 q11EdgeS003G012082F04AtanP6 q11EdgeS003G012082F04AtanP5_exact hBridge19
def q11EdgeS003G012082F04AtanSeries : QI := ⟨((5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101 : Rat) / (45045 * 2 ^ 520)), ((5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G012082F04AtanShifted : QI := ⟨((5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101 : Rat) / (45045 * 2 ^ 520)), ((5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G012082F04AtanPositive : QI := ⟨((4523236443222184682263912380736125936079022133748834170313300462297641113475044663148052692633161235025201634057450656435711700364220364124555626601672126078992794645892093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4523236443224866780080350084953276577448720475286122977951509558256110041639981437129118728675990705620796324054460295644884883772198024565724070222967764491409891599492655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G012082F04AtanValue : QI := ⟨((421613692291 : Rat) / 274877906944), ((843227384583 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4c772c5a8ae9d442 : q11EdgeS003G012082F04AtanSeries.lo = N3.frac (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0794cb70e9e75d22 : q11EdgeS003G012082F04AtanSeries.hi = N3.frac (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanSeries_exact : atser q11EdgeS003G012082F04AtanRatio = q11EdgeS003G012082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082F04AtanRatio q11EdgeS003G012082F04AtanDown q11EdgeS003G012082F04AtanUp q11EdgeS003G012082F04AtanH0 q11EdgeS003G012082F04AtanP6 q11EdgeS003G012082F04AtanSeries
    q11EdgeS003G012082F04AtanDown_exact q11EdgeS003G012082F04AtanUp_exact q11EdgeS003G012082F04AtanH0_exact q11EdgeS003G012082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F04AtanDown = N3.frac (40672593539) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082F04AtanUp = N3.frac (10168148385) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G012082F04AtanH0 = N3.frac (8943418008373202762338868705966603094902622749406573246453203181520397826310783582630970417346776176046487120684971921890573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82bcba803ec5fc16
  have hBridge7 : q11EdgeS003G012082F04AtanP6 = N3.frac (20493795557499590896900030915111638976265588223941047638404748597272277289159699297856439646464470664333641948176508395971483121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0a3a79984777945f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (40672593539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40672593539 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G012082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (40672593539 : Int) * (8943418008373202762338868705966603094902622749406573246453203181520397826310783582630970417346776176046487120684971921890573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (363752005503936174572240823858866551787513817871668207107822806386560776827117620548943680017878622220347478628418302244682932064807847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanH0) = N3.frac (363752005503936174572240823858866551787513817871668207107822806386560776827117620548943680017878622220347478628418302244682932064807847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40672593539 : Int) * (20493795557499590896900030915111638976265588223941047638404748597272277289159699297856439646464470664333641948176508395971483121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (833535816781544763708399412526869904889760337945099139294672186064335738294893220401178663714334273735231523241743228217568998015432155219 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanP6) = N3.frac (833535816781544763708399412526869904889760337945099139294672186064335738294893220401178663714334273735231523241743228217568998015432155219) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (833535816781544763708399412526869904889760337945099139294672186064335738294893220401178663714334273735231523241743228217568998015432155219 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (833535816781544763708399412526869904889760337945099139294672186064335738294893220401178663714334273735231523241743228217568998015432155219 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanP6) / (13 : Rat)) = N3.frac (833535816781544763708399412526869904889760337945099139294672186064335738294893220401178663714334273735231523241743228217568998015432155219) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((363752005503936174572240823858866551787513817871668207107822806386560776827117620548943680017878622220347478628418302244682932064807847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (833535816781544763708399412526869904889760337945099139294672186064335738294893220401178663714334273735231523241743228217568998015432155219 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanH0) - ((q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanP6) / (13 : Rat))) = N3.frac (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((363752005503936174572240823858866551787513817871668207107822806386560776827117620548943680017878622220347478628418302244682932064807847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (833535816781544763708399412526869904889760337945099139294672186064335738294893220401178663714334273735231523241743228217568998015432155219 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5716739488074044855506162222125096999016500600881515671779081506529644915257030695625454548269767847423149967463084682993999740915078336058016871277112031953771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanH0) + ((q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanP6) / (13 : Rat))) = N3.frac (5716739488074044855506162222125096999016500600881515671779081506529644915257030695625454548269767847423149967463084682993999740915078336058016871277112031953771) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10168148385 : Int) * 1099511627776 - (40672593539 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G012082F04AtanUp - q11EdgeS003G012082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5716739488074044855506162222125096999016500600881515671779081506529644915257030695625454548269767847423149967463084682993999740915078336058016871277112031953771 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanH0) + ((q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G012082F04AtanUp - q11EdgeS003G012082F04AtanDown)) = N3.frac (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G012082F04AtanSeries.lo = N3.frac (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c772c5a8ae9d442
  have hBridge52 : q11EdgeS003G012082F04AtanSeries.hi = N3.frac (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0794cb70e9e75d22
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanH0) - ((q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanP6) / (13 : Rat))) = q11EdgeS003G012082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanH0) + ((q11EdgeS003G012082F04AtanDown * q11EdgeS003G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G012082F04AtanUp - q11EdgeS003G012082F04AtanDown)) = q11EdgeS003G012082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eeb213010cdb7382 : q11EdgeS003G012082F04AtanShifted.lo = N3.frac (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ef4a6d67435b6f8 : q11EdgeS003G012082F04AtanShifted.hi = N3.frac (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanShifted_exact : atanS q11EdgeS003G012082F04AtanReduced = q11EdgeS003G012082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082F04AtanReduced q11EdgeS003G012082F04AtanRatio q11EdgeS003G012082F04AtanIndex q11EdgeS003G012082F04AtanSeries q11EdgeS003G012082F04AtanShifted
    q11EdgeS003G012082F04AtanIndex_exact q11EdgeS003G012082F04AtanRatio_exact q11EdgeS003G012082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F04AtanSeries.lo = N3.frac (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c772c5a8ae9d442
  have hBridge5 : q11EdgeS003G012082F04AtanSeries.hi = N3.frac (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0794cb70e9e75d22
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G012082F04AtanSeries.lo) = N3.frac (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G012082F04AtanSeries.hi) = N3.frac (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G012082F04AtanShifted.lo = N3.frac (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eeb213010cdb7382
  have hBridge17 : q11EdgeS003G012082F04AtanShifted.hi = N3.frac (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ef4a6d67435b6f8
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G012082F04AtanSeries.lo) = q11EdgeS003G012082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G012082F04AtanSeries.hi) = q11EdgeS003G012082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G012082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7ebaaf0e88e0cc63 : q11EdgeS003G012082F04AtanPositive.lo = N3.frac (4523236443222184682263912380736125936079022133748834170313300462297641113475044663148052692633161235025201634057450656435711700364220364124555626601672126078992794645892093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcab72cdd160edca : q11EdgeS003G012082F04AtanPositive.hi = N3.frac (4523236443224866780080350084953276577448720475286122977951509558256110041639981437129118728675990705620796324054460295644884883772198024565724070222967764491409891599492655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F04AtanPositive_exact : atanP q11EdgeS003G012082F04AtanMagnitude = q11EdgeS003G012082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082F04AtanMagnitude q11EdgeS003G012082F04AtanReduced q11EdgeS003G012082F04AtanShifted q11EdgeS003G012082F04AtanPositive
    q11EdgeS003G012082F04AtanReduced_exact q11EdgeS003G012082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F04AtanMagnitude = N3.frac (34807021163246413259221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (34807021163246413259221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33519456949896413259220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082F04AtanShifted.lo = N3.frac (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eeb213010cdb7382
  have hBridge24 : q11EdgeS003G012082F04AtanShifted.hi = N3.frac (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ef4a6d67435b6f8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5716739488214664018955146092187681046232533777123961275115425132020095640503355565600590890628087035835644963303979087106363502243403790122490412088733872931691 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4523236443222184682263912380736125936079022133748834170313300462297641113475044663148052692633161235025201634057450656435711700364220364124555626601672126078992794645892093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082F04AtanShifted.hi) = N3.frac (4523236443222184682263912380736125936079022133748834170313300462297641113475044663148052692633161235025201634057450656435711700364220364124555626601672126078992794645892093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5716739488074044849729759011828991786517292672070307230893042364570107879944952446199607881886157830042981827922748166008845284849797764510263715030167196286101 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4523236443224866780080350084953276577448720475286122977951509558256110041639981437129118728675990705620796324054460295644884883772198024565724070222967764491409891599492655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082F04AtanShifted.lo) = N3.frac (4523236443224866780080350084953276577448720475286122977951509558256110041639981437129118728675990705620796324054460295644884883772198024565724070222967764491409891599492655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082F04AtanPositive.lo = N3.frac (4523236443222184682263912380736125936079022133748834170313300462297641113475044663148052692633161235025201634057450656435711700364220364124555626601672126078992794645892093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ebaaf0e88e0cc63
  have hBridge46 : q11EdgeS003G012082F04AtanPositive.hi = N3.frac (4523236443224866780080350084953276577448720475286122977951509558256110041639981437129118728675990705620796324054460295644884883772198024565724070222967764491409891599492655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcab72cdd160edca
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4523236443222184682263912380736125936079022133748834170313300462297641113475044663148052692633161235025201634057450656435711700364220364124555626601672126078992794645892093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4523236443222184682263912380736125936079022133748834170313300462297641113475044663148052692633161235025201634057450656435711700364220364124555626601672126078992794645892093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082F04AtanShifted.hi) = q11EdgeS003G012082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4523236443224866780080350084953276577448720475286122977951509558256110041639981437129118728675990705620796324054460295644884883772198024565724070222967764491409891599492655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4523236443224866780080350084953276577448720475286122977951509558256110041639981437129118728675990705620796324054460295644884883772198024565724070222967764491409891599492655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082F04AtanShifted.lo) = q11EdgeS003G012082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082F04AtanValue_exact : atanI q11EdgeS003G012082F04AtanArgument = q11EdgeS003G012082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082F04AtanArgument q11EdgeS003G012082F04AtanMagnitude q11EdgeS003G012082F04AtanPositive q11EdgeS003G012082F04AtanValue
    q11EdgeS003G012082F04AtanMagnitude_exact q11EdgeS003G012082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F04AtanArgument = N3.frac (34807021163246413259221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (34807021163246413259221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34807021163246413259221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082F04AtanPositive.lo = N3.frac (4523236443222184682263912380736125936079022133748834170313300462297641113475044663148052692633161235025201634057450656435711700364220364124555626601672126078992794645892093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ebaaf0e88e0cc63
  have hBridge10 : q11EdgeS003G012082F04AtanPositive.hi = N3.frac (4523236443224866780080350084953276577448720475286122977951509558256110041639981437129118728675990705620796324054460295644884883772198024565724070222967764491409891599492655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcab72cdd160edca
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686454769164 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4523236443222184682263912380736125936079022133748834170313300462297641113475044663148052692633161235025201634057450656435711700364220364124555626601672126078992794645892093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 343882443756086935139750201901853389006407367205021728969762314954671945000686553386963377399090602165079570419505107323863096917900679602932398925648902080112748749737951232 rfl
  have hInt13 : (4523236443222184682263912380736125936079022133748834170313300462297641113475044663148052692633161235025201634057450656435711700364220364124555626601672126078992794645892093057 : Int) * 1099511627776 < ((1686454769164 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2605115154897547275555132395970130687225565452075175339875734878563134992180284753107374648777316453012154243311013760648340729504287470998811271579619936319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G012082F04AtanPositive.lo) = N3.frac (1686454769164) 1099511627776 := root129_rdn_cert (1686454769164 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686454769166 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4523236443224866780080350084953276577448720475286122977951509558256110041639981437129118728675990705620796324054460295644884883772198024565724070222967764491409891599492655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 343882581108328137944589073029299018526445636038249850869819220784509975863836340091942218569329360342018735929466479344971806409030258456440217386214745785878453218101428223 rfl
  have hInt17 : (4523236443224866780080350084953276577448720475286122977951509558256110041639981437129118728675990705620796324054460295644884883772198024565724070222967764491409891599492655999 : Int) * 1099511627776 ≤ (1686454769166 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2605115017545306072750293524842685057705527183241947217975677972733296961317134966402395807607077694835215077801052388627232020013157892145303453119054092614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G012082F04AtanPositive.hi) = N3.frac (1686454769166) 1099511627776 := root129_rup_cert (1686454769166 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082F04AtanValue.lo = N3.frac (421613692291) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G012082F04AtanValue.hi = N3.frac (843227384583) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686454769164 : Int) * 274877906944 = (421613692291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082F04AtanPositive.lo) = q11EdgeS003G012082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686454769166 : Int) * 549755813888 = (843227384583 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082F04AtanPositive.hi) = q11EdgeS003G012082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082F04 : EV := ⟨⟨((7446980693853 : Rat) / 1099511627776), ((465436293385 : Rat) / 68719476736)⟩, ⟨((4240814106233 : Rat) / 2199023255552), ((2120407053161 : Rat) / 1099511627776)⟩, ⟨((421613692291 : Rat) / 274877906944), ((843227384583 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G012082F04AtU_exact : edge q11EdgeS003G012082F04U q11EdgeS003G012082Y = q11EdgeS003G012082F04 := by
  refine q11Edge082_exact q11EdgeS003G012082F04U q11EdgeS003G012082Y q11EdgeS003G012082F04LogArgument q11EdgeS003G012082F04AtanArgument q11EdgeS003G012082F04LogValue q11EdgeS003G012082F04AtanValue q11EdgeS003G012082F04
    q11EdgeS003G012082F04LogArgument_exact q11EdgeS003G012082F04AtanArgument_exact q11EdgeS003G012082F04LogValue_exact q11EdgeS003G012082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F04U = N3.frac (34807021163246413259221) (5063226162868732645000) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (5063226162868732645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063226162868732644999 rfl
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (34807021163246413259221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34807021163246413259221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082F04LogValue.lo = N3.frac (4240814106233) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G012082F04LogValue.hi = N3.frac (2120407053161) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4240814106233 : Int) * (2199023255552 : Int) = (4240814106233 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.lo) = N3.frac (4240814106233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2120407053161 : Int) * (1099511627776 : Int) = (2120407053161 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.hi) = N3.frac (2120407053161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082F04AtanValue.lo = N3.frac (421613692291) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G012082F04AtanValue.hi = N3.frac (843227384583) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4240814106233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2041790850681 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.lo) - (1 : Rat)) = N3.frac (2041790850681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34807021163246413259221 : Int) * (2041790850681 : Int) * (11134152080267661440636199895040000 : Int) = (71068657350576464300166923357379501 : Int) * 5063226162868732645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.lo) - (1 : Rat))) = N3.frac (71068657350576464300166923357379501) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2174639078177277625124257792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (421613692291 : Int) * (2174639078177277625124257792 : Int) = (848210471956641209820078125 : Int) * 1012645232573746529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082F04AtanValue.lo) = N3.frac (848210471956641209820078125) (2174639078177277625124257792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2174639078177277625124257792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((71068657350576464300166923357379501 : Int) * 2174639078177277625124257792 + (848210471956641209820078125 : Int) * 11134152080267661440636199895040000) * (11134152080267661440636199895040000 : Int) = (75411494966994467294445723357379501 : Int) * 11134152080267661440636199895040000 * 2174639078177277625124257792 := rfl
  have hBridge57 : ((q11EdgeS003G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F04AtanValue.lo)) = N3.frac (75411494966994467294445723357379501) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2120407053161 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1020895425385 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.hi) - (1 : Rat)) = N3.frac (1020895425385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1113415208026766144063619989504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34807021163246413259221 : Int) * (1020895425385 : Int) * (1113415208026766144063619989504000 : Int) = (7106865735367428918369585413745017 : Int) * 5063226162868732645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.hi) - (1 : Rat))) = N3.frac (7106865735367428918369585413745017) (1113415208026766144063619989504000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (843227384583 : Int) * (4349278156354555250248515584 : Int) = (1696420943915294238723515625 : Int) * 1012645232573746529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082F04AtanValue.hi) = N3.frac (1696420943915294238723515625) (4349278156354555250248515584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1113415208026766144063619989504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1113415208026766144063619989504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7106865735367428918369585413745017 : Int) * 4349278156354555250248515584 + (1696420943915294238723515625 : Int) * 1113415208026766144063619989504000) * (1113415208026766144063619989504000 : Int) = (7541149497009744243482805413745017 : Int) * 1113415208026766144063619989504000 * 4349278156354555250248515584 := rfl
  have hBridge77 : ((q11EdgeS003G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F04AtanValue.hi)) = N3.frac (7541149497009744243482805413745017) (1113415208026766144063619989504000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11134152080267661440636199895040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7446980693853 : Int) * 11134152080267661440636199895040000 ≤ (75411494966994467294445723357379501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5225384155350508239933953095499776 rfl
  have hInt80 : (75411494966994467294445723357379501 : Int) * 1099511627776 < ((7446980693853 : Int)+1) * 11134152080267661440636199895040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5908767924917153200702246799540223 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F04AtanValue.lo))) = N3.frac (7446980693853) 1099511627776 := root129_rdn_cert (7446980693853 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1113415208026766144063619989504000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7446980694160 : Int)-1) * 1113415208026766144063619989504000 < (7541149497009744243482805413745017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993209514368473438962591771656191 rfl
  have hInt84 : (7541149497009744243482805413745017 : Int) * 1099511627776 ≤ (7446980694160 : Int) * 1113415208026766144063619989504000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120205693658292705101028217847808 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F04AtanValue.hi))) = N3.frac (7446980694160) 1099511627776 := root129_rup_cert (7446980694160 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082F04.g.lo = N3.frac (7446980693853) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7446980693853 : Int) * 1099511627776 = (7446980693853 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F04AtanValue.lo))) = q11EdgeS003G012082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082F04.g.hi = N3.frac (465436293385) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7446980694160 : Int) * 68719476736 = (465436293385 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F04AtanValue.hi))) = q11EdgeS003G012082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082F04.l.lo = N3.frac (4240814106233) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4240814106233 : Int) * 2199023255552 = (4240814106233 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.lo) = q11EdgeS003G012082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082F04.l.hi = N3.frac (2120407053161) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2120407053161 : Int) * 1099511627776 = (2120407053161 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F04LogValue.hi) = q11EdgeS003G012082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082F04.a.lo = N3.frac (421613692291) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421613692291 : Int) * 274877906944 = (421613692291 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G012082F04AtanValue.lo = q11EdgeS003G012082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082F04.a.hi = N3.frac (843227384583) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (843227384583 : Int) * 549755813888 = (843227384583 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G012082F04AtanValue.hi = q11EdgeS003G012082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082F04_exact : edge (q11EdgeS003G012082X + frequencyEdge 4) q11EdgeS003G012082Y = q11EdgeS003G012082F04 := by
  rw [q11EdgeS003G012082F04U_exact]
  exact q11EdgeS003G012082F04AtU_exact

end Li2Lean.P0.Q11Data
end
