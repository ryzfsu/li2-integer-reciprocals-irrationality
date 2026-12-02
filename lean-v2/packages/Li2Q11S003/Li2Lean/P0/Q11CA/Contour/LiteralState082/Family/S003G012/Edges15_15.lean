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
def q11EdgeS003G012082E2U : Rat := ((1896051104599651066721 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082E2LogArgument : Rat := ((5252831394753161268724340821787633193691841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082E2AtanArgument : Rat := ((1896051104599651066721 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082E2U_exact : q11EdgeS003G012082X - 2 = q11EdgeS003G012082E2U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 1 - (2 : Int) * 5063226162868732645000) * (5063226162868732645000 : Int) = (1896051104599651066721 : Int) * 5063226162868732645000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082X - (2 : Rat)) = N3.frac (1896051104599651066721) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082E2U = N3.frac (1896051104599651066721) (5063226162868732645000) := rfl
  have hInt9 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1896051104599651066721 : Int) * 5063226162868732645000 = (1896051104599651066721 : Int) * 5063226162868732645000 := rfl
  have hBridge12 : (q11EdgeS003G012082X - (2 : Rat)) = q11EdgeS003G012082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082E2LogArgument_exact : q11EdgeS003G012082E2U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082E2LogArgument := by
  have hBridge1 : q11EdgeS003G012082E2U = N3.frac (1896051104599651066721) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896051104599651066721 : Int) * (1896051104599651066721 : Int) * (25636259176358429956649613388488696025000000 : Int) = (3595009791253556950501840821787633193691841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082E2U * q11EdgeS003G012082E2U) = N3.frac (3595009791253556950501840821787633193691841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2U ^ 2) = (q11EdgeS003G012082E2U * q11EdgeS003G012082E2U) := pow_two q11EdgeS003G012082E2U
  have hBridge8 : (q11EdgeS003G012082E2U ^ 2) = N3.frac (3595009791253556950501840821787633193691841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3595009791253556950501840821787633193691841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (5252831394753161268724340821787633193691841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082E2U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (5252831394753161268724340821787633193691841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082E2LogArgument = N3.frac (5252831394753161268724340821787633193691841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5252831394753161268724340821787633193691841 : Int) * 25636259176358429956649613388488696025000000 = (5252831394753161268724340821787633193691841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082E2U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082E2AtanArgument_exact : q11EdgeS003G012082E2U / q11EdgeS003G012082Y = q11EdgeS003G012082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G012082E2U = N3.frac (1896051104599651066721) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1896051104599651066721 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (1896051104599651066721 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082E2U / q11EdgeS003G012082Y) = N3.frac (1896051104599651066721) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082E2AtanArgument = N3.frac (1896051104599651066721) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1896051104599651066721 : Int) * 1287564213350000000000 = (1896051104599651066721 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082E2U / q11EdgeS003G012082Y) = q11EdgeS003G012082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082E2LogK : Int := -2
def q11EdgeS003G012082E2LogDown : Rat := ((450576596027 : Rat) / 549755813888)
def q11EdgeS003G012082E2LogUp : Rat := ((901153192055 : Rat) / 1099511627776)
def q11EdgeS003G012082E2LogY : Rat := ((-99179217861 : Rat) / 1000332409915)
theorem q11EdgeS003G012082E2LogK_exact : logRed q11EdgeS003G012082E2LogArgument = q11EdgeS003G012082E2LogK := by
  have hBridge1 : q11EdgeS003G012082E2LogArgument = N3.frac (5252831394753161268724340821787633193691841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4075365026412904361091589328876078571650239 : Int) * 5252831394753161268724340821787633193691841 + (835036235534797447343679036479940691653768 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082E2LogArgument.num = (5252831394753161268724340821787633193691841 : Int) ∧ q11EdgeS003G012082E2LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (-4075365026412904361091589328876078571650239) (835036235534797447343679036479940691653768) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5252831394753161268724340821787633193691841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5252831394753161268724340821787633193691841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5252831394753161268724340821787633193691841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3204532397044803744581201673561087003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5252831394753161268724340821787633193691841 : Int) * 8 * (3204532397044803744581201673561087003125000 : Int) = (5252831394753161268724340821787633193691841 : Int) * 25636259176358429956649613388488696025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G012082E2LogArgument / pow2z (-3 : Int)) = N3.frac (5252831394753161268724340821787633193691841) (3204532397044803744581201673561087003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3204532397044803744581201673561087003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3204532397044803744581201673561087003124999 rfl
  have hInt42 : (4 : Int) * 3204532397044803744581201673561087003125000 < (5252831394753161268724340821787633193691841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2940364596080268827848215771118551568575522 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G012082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G012082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5252831394753161268724340821787633193691841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G012082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G012082E2LogDown_exact : rdn (q11EdgeS003G012082E2LogArgument / pow2z q11EdgeS003G012082E2LogK) = q11EdgeS003G012082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G012082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G012082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G012082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G012082E2LogArgument = N3.frac (5252831394753161268724340821787633193691841) (25636259176358429956649613388488696025000000) := rfl
  have hInt11 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5252831394753161268724340821787633193691841 : Int) * 4 * (6409064794089607489162403347122174006250000 : Int) = (5252831394753161268724340821787633193691841 : Int) * 25636259176358429956649613388488696025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082E2LogArgument / pow2z q11EdgeS003G012082E2LogK) = N3.frac (5252831394753161268724340821787633193691841) (6409064794089607489162403347122174006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6409064794089607489162403347122174006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (901153192054 : Int) * 6409064794089607489162403347122174006250000 ≤ (5252831394753161268724340821787633193691841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3162750530293348930925198526312746502675616 rfl
  have hInt19 : (5252831394753161268724340821787633193691841 : Int) * 1099511627776 < ((901153192054 : Int)+1) * 6409064794089607489162403347122174006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3246314263796258558237204820809427503574383 rfl
  have hBridge20 : (rdn (q11EdgeS003G012082E2LogArgument / pow2z q11EdgeS003G012082E2LogK)) = N3.frac (901153192054) 1099511627776 := root129_rdn_cert (901153192054 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G012082E2LogDown = N3.frac (450576596027) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (901153192054 : Int) * 549755813888 = (450576596027 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G012082E2LogArgument / pow2z q11EdgeS003G012082E2LogK)) = q11EdgeS003G012082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G012082E2LogUp_exact : rup (q11EdgeS003G012082E2LogArgument / pow2z q11EdgeS003G012082E2LogK) = q11EdgeS003G012082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G012082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G012082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G012082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G012082E2LogArgument = N3.frac (5252831394753161268724340821787633193691841) (25636259176358429956649613388488696025000000) := rfl
  have hInt18 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5252831394753161268724340821787633193691841 : Int) * 4 * (6409064794089607489162403347122174006250000 : Int) = (5252831394753161268724340821787633193691841 : Int) * 25636259176358429956649613388488696025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G012082E2LogArgument / pow2z q11EdgeS003G012082E2LogK) = N3.frac (5252831394753161268724340821787633193691841) (6409064794089607489162403347122174006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6409064794089607489162403347122174006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((901153192055 : Int)-1) * 6409064794089607489162403347122174006250000 < (5252831394753161268724340821787633193691841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3162750530293348930925198526312746502675615 rfl
  have hInt26 : (5252831394753161268724340821787633193691841 : Int) * 1099511627776 ≤ (901153192055 : Int) * 6409064794089607489162403347122174006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3246314263796258558237204820809427503574384 rfl
  have hBridge27 : (rup (q11EdgeS003G012082E2LogArgument / pow2z q11EdgeS003G012082E2LogK)) = N3.frac (901153192055) 1099511627776 := root129_rup_cert (901153192055 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G012082E2LogUp = N3.frac (901153192055) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (901153192055 : Int) * 1099511627776 = (901153192055 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G012082E2LogArgument / pow2z q11EdgeS003G012082E2LogK)) = q11EdgeS003G012082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G012082E2LogY_exact : logCoordinate q11EdgeS003G012082E2LogDown = q11EdgeS003G012082E2LogY := by
  have hBridge1 : q11EdgeS003G012082E2LogDown = N3.frac (450576596027) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450576596027 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99179217861 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082E2LogDown - (1 : Rat)) = N3.frac (-99179217861) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450576596027 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000332409915 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082E2LogDown + (1 : Rat)) = N3.frac (1000332409915) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-99179217861 : Int) * 549755813888 * (1000332409915 : Int) = (-99179217861 : Int) * 549755813888 * (1000332409915 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082E2LogDown - (1 : Rat)) / (q11EdgeS003G012082E2LogDown + (1 : Rat))) = N3.frac (-99179217861) (1000332409915) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082E2LogDown = ((q11EdgeS003G012082E2LogDown - (1 : Rat)) / (q11EdgeS003G012082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082E2LogDown = N3.frac (-99179217861) (1000332409915) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt23 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-99179217861 : Int) * 1000332409915 = (-99179217861 : Int) * 1000332409915 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082E2LogDown = q11EdgeS003G012082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082E2LogH0 : Rat := ((77510985222296509949024753314255394217778323607109916064443482696163742582409892351991726885966257394860999866624361011132 : Rat) / 77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125)
def q11EdgeS003G012082E2LogH1 : Rat := ((77663578995467738087781071756522922714975345012005969084582905115702553998877423761033287373754701 : Rat) / 231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375)
def q11EdgeS003G012082E2LogH2 : Rat := ((15539920866145945609345380974829630773893756499605830623216932336762435552 : Rat) / 77153701060594518160998836492683296498935369660918173014592053100075203125)
def q11EdgeS003G012082E2LogH3 : Rat := ((11099523458445205471748146928775687759187363222087 : Rat) / 77102433314448240363806782158560722261881314448125)
def q11EdgeS003G012082E2LogH4 : Rat := ((11095842888889544806117364 : Rat) / 99065828102308807440415275)
def q11EdgeS003G012082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082E2LogP1 : Rat := ((9836517255519701415321 : Rat) / 1000664930326351590307225)
def q11EdgeS003G012082E2LogP2 : Rat := ((96757071718136838903775965288796650533533041 : Rat) / 1001330302785042082646841326734554834569887200625)
def q11EdgeS003G012082E2LogP3 : Rat := ((951752605549010299442378783580970654450993301696363806178217121161 : Rat) / 1001996117670058677415569305099783071414745060531404844345351338962015625)
def q11EdgeS003G012082E2LogP4 : Rat := ((9361930927468675734776945873791138803069850969746852197355399337706740094882805838707681 : Rat) / 1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625)
def q11EdgeS003G012082E2LogP5 : Rat := ((92088795113029191090276144639004777493347701910097158069823034392818120922162395705014543081539679261293780601 : Rat) / 1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625)
def q11EdgeS003G012082E2LogP6 : Rat := ((905833022169329990633640418233650515290364407037440641425317080750920782041481354585496961771206036677246226525835539806914553987921 : Rat) / 1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625)
theorem q11EdgeS003G012082E2LogH6_exact : hsum (q11EdgeS003G012082E2LogY ^ 2) 6 0 = q11EdgeS003G012082E2LogH6 := by
  have hBridge1 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt2 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge6 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge8 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082E2LogH5_exact : hsum (q11EdgeS003G012082E2LogY ^ 2) 5 1 = q11EdgeS003G012082E2LogH5 := by
  have hBridge1 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt2 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge6 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge8 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9836517255519701415321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1000664930326351590307225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH6)) = q11EdgeS003G012082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 5 0 q11EdgeS003G012082E2LogH6 q11EdgeS003G012082E2LogH5 q11EdgeS003G012082E2LogH6_exact hBridge32
theorem q11EdgeS003G012082E2LogH4_exact : hsum (q11EdgeS003G012082E2LogY ^ 2) 4 2 = q11EdgeS003G012082E2LogH4 := by
  have hBridge1 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt2 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge6 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge8 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E2LogH4 = N3.frac (11095842888889544806117364) (99065828102308807440415275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11007314233589867493379475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9836517255519701415321 : Int) * (1 : Int) * (11007314233589867493379475 : Int) = (9836517255519701415321 : Int) * 1000664930326351590307225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH5) = N3.frac (9836517255519701415321) (11007314233589867493379475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11007314233589867493379475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99065828102308807440415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11007314233589867493379475 + (9836517255519701415321 : Int) * 9) * (99065828102308807440415275 : Int) = (11095842888889544806117364 : Int) * 9 * 11007314233589867493379475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH5)) = N3.frac (11095842888889544806117364) (99065828102308807440415275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99065828102308807440415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99065828102308807440415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11095842888889544806117364 : Int) * 99065828102308807440415275 = (11095842888889544806117364 : Int) * 99065828102308807440415275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH5)) = q11EdgeS003G012082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 4 1 q11EdgeS003G012082E2LogH5 q11EdgeS003G012082E2LogH4 q11EdgeS003G012082E2LogH5_exact hBridge32
theorem q11EdgeS003G012082E2LogH3_exact : hsum (q11EdgeS003G012082E2LogY ^ 2) 3 3 = q11EdgeS003G012082E2LogH3 := by
  have hBridge1 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt2 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge6 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge8 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E2LogH3 = N3.frac (11099523458445205471748146928775687759187363222087) (77102433314448240363806782158560722261881314448125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E2LogH4 = N3.frac (11095842888889544806117364) (99065828102308807440415275) := rfl
  have hInt19 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99065828102308807440415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11014633330635462909115254594080103180268759206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9836517255519701415321 : Int) * (11095842888889544806117364 : Int) * (11014633330635462909115254594080103180268759206875 : Int) = (12127161115677508947556047813654939845514859316 : Int) * 1000664930326351590307225 * 99065828102308807440415275 := rfl
  have hBridge23 : ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH4) = N3.frac (12127161115677508947556047813654939845514859316) (11014633330635462909115254594080103180268759206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11014633330635462909115254594080103180268759206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77102433314448240363806782158560722261881314448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11014633330635462909115254594080103180268759206875 + (12127161115677508947556047813654939845514859316 : Int) * 7) * (77102433314448240363806782158560722261881314448125 : Int) = (11099523458445205471748146928775687759187363222087 : Int) * 7 * 11014633330635462909115254594080103180268759206875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH4)) = N3.frac (11099523458445205471748146928775687759187363222087) (77102433314448240363806782158560722261881314448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77102433314448240363806782158560722261881314448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77102433314448240363806782158560722261881314448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11099523458445205471748146928775687759187363222087 : Int) * 77102433314448240363806782158560722261881314448125 = (11099523458445205471748146928775687759187363222087 : Int) * 77102433314448240363806782158560722261881314448125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH4)) = q11EdgeS003G012082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 3 2 q11EdgeS003G012082E2LogH4 q11EdgeS003G012082E2LogH3 q11EdgeS003G012082E2LogH4_exact hBridge32
theorem q11EdgeS003G012082E2LogH2_exact : hsum (q11EdgeS003G012082E2LogY ^ 2) 2 4 = q11EdgeS003G012082E2LogH2 := by
  have hBridge1 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt2 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge6 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge8 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E2LogH2 = N3.frac (15539920866145945609345380974829630773893756499605830623216932336762435552) (77153701060594518160998836492683296498935369660918173014592053100075203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E2LogH3 = N3.frac (11099523458445205471748146928775687759187363222087) (77102433314448240363806782158560722261881314448125) := rfl
  have hInt19 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77102433314448240363806782158560722261881314448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77153701060594518160998836492683296498935369660918173014592053100075203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9836517255519701415321 : Int) * (11099523458445205471748146928775687759187363222087 : Int) * (77153701060594518160998836492683296498935369660918173014592053100075203125 : Int) = (109180654027041977145613676292971474106682567422196020298521716747394927 : Int) * 1000664930326351590307225 * 77102433314448240363806782158560722261881314448125 := rfl
  have hBridge23 : ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH3) = N3.frac (109180654027041977145613676292971474106682567422196020298521716747394927) (77153701060594518160998836492683296498935369660918173014592053100075203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77153701060594518160998836492683296498935369660918173014592053100075203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77153701060594518160998836492683296498935369660918173014592053100075203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77153701060594518160998836492683296498935369660918173014592053100075203125 + (109180654027041977145613676292971474106682567422196020298521716747394927 : Int) * 5) * (77153701060594518160998836492683296498935369660918173014592053100075203125 : Int) = (15539920866145945609345380974829630773893756499605830623216932336762435552 : Int) * 5 * 77153701060594518160998836492683296498935369660918173014592053100075203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH3)) = N3.frac (15539920866145945609345380974829630773893756499605830623216932336762435552) (77153701060594518160998836492683296498935369660918173014592053100075203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77153701060594518160998836492683296498935369660918173014592053100075203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77153701060594518160998836492683296498935369660918173014592053100075203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15539920866145945609345380974829630773893756499605830623216932336762435552 : Int) * 77153701060594518160998836492683296498935369660918173014592053100075203125 = (15539920866145945609345380974829630773893756499605830623216932336762435552 : Int) * 77153701060594518160998836492683296498935369660918173014592053100075203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH3)) = q11EdgeS003G012082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 2 3 q11EdgeS003G012082E2LogH3 q11EdgeS003G012082E2LogH2 q11EdgeS003G012082E2LogH3_exact hBridge32
theorem q11EdgeS003G012082E2LogH1_exact : hsum (q11EdgeS003G012082E2LogY ^ 2) 1 5 = q11EdgeS003G012082E2LogH1 := by
  have hBridge1 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt2 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge6 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge8 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E2LogH1 = N3.frac (77663578995467738087781071756522922714975345012005969084582905115702553998877423761033287373754701) (231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E2LogH2 = N3.frac (15539920866145945609345380974829630773893756499605830623216932336762435552) (77153701060594518160998836492683296498935369660918173014592053100075203125) := rfl
  have hInt19 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77153701060594518160998836492683296498935369660918173014592053100075203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77205002896219972313172882604499373522826491476600424298338471361225831564795921423087323030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9836517255519701415321 : Int) * (15539920866145945609345380974829630773893756499605830623216932336762435552 : Int) * (77205002896219972313172882604499373522826491476600424298338471361225831564795921423087323030078125 : Int) = (152858699749255258202729717341183064049617845135181595414811251492240811360500779315321447892192 : Int) * 1000664930326351590307225 * 77153701060594518160998836492683296498935369660918173014592053100075203125 := rfl
  have hBridge23 : ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH2) = N3.frac (152858699749255258202729717341183064049617845135181595414811251492240811360500779315321447892192) (77205002896219972313172882604499373522826491476600424298338471361225831564795921423087323030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77205002896219972313172882604499373522826491476600424298338471361225831564795921423087323030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77205002896219972313172882604499373522826491476600424298338471361225831564795921423087323030078125 + (152858699749255258202729717341183064049617845135181595414811251492240811360500779315321447892192 : Int) * 3) * (231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375 : Int) = (77663578995467738087781071756522922714975345012005969084582905115702553998877423761033287373754701 : Int) * 3 * 77205002896219972313172882604499373522826491476600424298338471361225831564795921423087323030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH2)) = N3.frac (77663578995467738087781071756522922714975345012005969084582905115702553998877423761033287373754701) (231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77663578995467738087781071756522922714975345012005969084582905115702553998877423761033287373754701 : Int) * 231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375 = (77663578995467738087781071756522922714975345012005969084582905115702553998877423761033287373754701 : Int) * 231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH2)) = q11EdgeS003G012082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 1 4 q11EdgeS003G012082E2LogH2 q11EdgeS003G012082E2LogH1 q11EdgeS003G012082E2LogH2_exact hBridge32
theorem q11EdgeS003G012082E2LogH0_exact : hsum (q11EdgeS003G012082E2LogY ^ 2) 0 6 = q11EdgeS003G012082E2LogH0 := by
  have hBridge1 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt2 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge6 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge8 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E2LogH0 = N3.frac (77510985222296509949024753314255394217778323607109916064443482696163742582409892351991726885966257394860999866624361011132) (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E2LogH1 = N3.frac (77663578995467738087781071756522922714975345012005969084582905115702553998877423761033287373754701) (231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375) := rfl
  have hInt19 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9836517255519701415321 : Int) * (77663578995467738087781071756522922714975345012005969084582905115702553998877423761033287373754701 : Int) * (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 : Int) = (254646378304778614806372695974681749739048550186309027915952026839731283469039832676607317751705008287133130739859058007 : Int) * 1000664930326351590307225 * 231615008688659916939518647813498120568479474429801272895015414083677494694387764269261969090234375 := rfl
  have hBridge23 : ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH1) = N3.frac (254646378304778614806372695974681749739048550186309027915952026839731283469039832676607317751705008287133130739859058007) (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 + (254646378304778614806372695974681749739048550186309027915952026839731283469039832676607317751705008287133130739859058007 : Int) * 1) * (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 : Int) = (77510985222296509949024753314255394217778323607109916064443482696163742582409892351991726885966257394860999866624361011132 : Int) * 1 * 77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH1)) = N3.frac (77510985222296509949024753314255394217778323607109916064443482696163742582409892351991726885966257394860999866624361011132) (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77510985222296509949024753314255394217778323607109916064443482696163742582409892351991726885966257394860999866624361011132 : Int) * 77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 = (77510985222296509949024753314255394217778323607109916064443482696163742582409892351991726885966257394860999866624361011132 : Int) * 77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082E2LogY ^ 2) * q11EdgeS003G012082E2LogH1)) = q11EdgeS003G012082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 0 5 q11EdgeS003G012082E2LogH1 q11EdgeS003G012082E2LogH0 q11EdgeS003G012082E2LogH1_exact hBridge32
theorem q11EdgeS003G012082E2LogP0_exact : (q11EdgeS003G012082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082E2LogP0 := by
  have hBridge1 : q11EdgeS003G012082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082E2LogP1_exact : (q11EdgeS003G012082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082E2LogP1 := by
  have hBridge1 : q11EdgeS003G012082E2LogP1 = N3.frac (9836517255519701415321) (1000664930326351590307225) := rfl
  have hBridge2 : q11EdgeS003G012082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt4 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge8 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge10 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9836517255519701415321 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1 * 1000664930326351590307225 := rfl
  have hBridge15 : (q11EdgeS003G012082E2LogP0 * (q11EdgeS003G012082E2LogY ^ 2)) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9836517255519701415321 : Int) * 1000664930326351590307225 = (9836517255519701415321 : Int) * 1000664930326351590307225 := rfl
  have hBridge19 : (q11EdgeS003G012082E2LogP0 * (q11EdgeS003G012082E2LogY ^ 2)) = q11EdgeS003G012082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 0 q11EdgeS003G012082E2LogP0 q11EdgeS003G012082E2LogP1 q11EdgeS003G012082E2LogP0_exact hBridge19
theorem q11EdgeS003G012082E2LogP2_exact : (q11EdgeS003G012082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082E2LogP2 := by
  have hBridge1 : q11EdgeS003G012082E2LogP2 = N3.frac (96757071718136838903775965288796650533533041) (1001330302785042082646841326734554834569887200625) := rfl
  have hBridge2 : q11EdgeS003G012082E2LogP1 = N3.frac (9836517255519701415321) (1000664930326351590307225) := rfl
  have hBridge3 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt4 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge8 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge10 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge9.trans hBridge8
  have hInt11 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001330302785042082646841326734554834569887200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9836517255519701415321 : Int) * (9836517255519701415321 : Int) * (1001330302785042082646841326734554834569887200625 : Int) = (96757071718136838903775965288796650533533041 : Int) * 1000664930326351590307225 * 1000664930326351590307225 := rfl
  have hBridge15 : (q11EdgeS003G012082E2LogP1 * (q11EdgeS003G012082E2LogY ^ 2)) = N3.frac (96757071718136838903775965288796650533533041) (1001330302785042082646841326734554834569887200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001330302785042082646841326734554834569887200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001330302785042082646841326734554834569887200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96757071718136838903775965288796650533533041 : Int) * 1001330302785042082646841326734554834569887200625 = (96757071718136838903775965288796650533533041 : Int) * 1001330302785042082646841326734554834569887200625 := rfl
  have hBridge19 : (q11EdgeS003G012082E2LogP1 * (q11EdgeS003G012082E2LogY ^ 2)) = q11EdgeS003G012082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 1 q11EdgeS003G012082E2LogP1 q11EdgeS003G012082E2LogP2 q11EdgeS003G012082E2LogP1_exact hBridge19
theorem q11EdgeS003G012082E2LogP3_exact : (q11EdgeS003G012082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082E2LogP3 := by
  have hBridge1 : q11EdgeS003G012082E2LogP3 = N3.frac (951752605549010299442378783580970654450993301696363806178217121161) (1001996117670058677415569305099783071414745060531404844345351338962015625) := rfl
  have hBridge2 : q11EdgeS003G012082E2LogP2 = N3.frac (96757071718136838903775965288796650533533041) (1001330302785042082646841326734554834569887200625) := rfl
  have hBridge3 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt4 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge8 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge10 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge9.trans hBridge8
  have hInt11 : (1001330302785042082646841326734554834569887200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001996117670058677415569305099783071414745060531404844345351338962015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96757071718136838903775965288796650533533041 : Int) * (9836517255519701415321 : Int) * (1001996117670058677415569305099783071414745060531404844345351338962015625 : Int) = (951752605549010299442378783580970654450993301696363806178217121161 : Int) * 1001330302785042082646841326734554834569887200625 * 1000664930326351590307225 := rfl
  have hBridge15 : (q11EdgeS003G012082E2LogP2 * (q11EdgeS003G012082E2LogY ^ 2)) = N3.frac (951752605549010299442378783580970654450993301696363806178217121161) (1001996117670058677415569305099783071414745060531404844345351338962015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001996117670058677415569305099783071414745060531404844345351338962015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001996117670058677415569305099783071414745060531404844345351338962015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (951752605549010299442378783580970654450993301696363806178217121161 : Int) * 1001996117670058677415569305099783071414745060531404844345351338962015625 = (951752605549010299442378783580970654450993301696363806178217121161 : Int) * 1001996117670058677415569305099783071414745060531404844345351338962015625 := rfl
  have hBridge19 : (q11EdgeS003G012082E2LogP2 * (q11EdgeS003G012082E2LogY ^ 2)) = q11EdgeS003G012082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 2 q11EdgeS003G012082E2LogP2 q11EdgeS003G012082E2LogP3 q11EdgeS003G012082E2LogP2_exact hBridge19
theorem q11EdgeS003G012082E2LogP4_exact : (q11EdgeS003G012082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082E2LogP4 := by
  have hBridge1 : q11EdgeS003G012082E2LogP4 = N3.frac (9361930927468675734776945873791138803069850969746852197355399337706740094882805838707681) (1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625) := rfl
  have hBridge2 : q11EdgeS003G012082E2LogP3 = N3.frac (951752605549010299442378783580970654450993301696363806178217121161) (1001996117670058677415569305099783071414745060531404844345351338962015625) := rfl
  have hBridge3 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt4 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge8 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge10 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge9.trans hBridge8
  have hInt11 : (1001996117670058677415569305099783071414745060531404844345351338962015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (951752605549010299442378783580970654450993301696363806178217121161 : Int) * (9836517255519701415321 : Int) * (1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625 : Int) = (9361930927468675734776945873791138803069850969746852197355399337706740094882805838707681 : Int) * 1001996117670058677415569305099783071414745060531404844345351338962015625 * 1000664930326351590307225 := rfl
  have hBridge15 : (q11EdgeS003G012082E2LogP3 * (q11EdgeS003G012082E2LogY ^ 2)) = N3.frac (9361930927468675734776945873791138803069850969746852197355399337706740094882805838707681) (1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9361930927468675734776945873791138803069850969746852197355399337706740094882805838707681 : Int) * 1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625 = (9361930927468675734776945873791138803069850969746852197355399337706740094882805838707681 : Int) * 1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625 := rfl
  have hBridge19 : (q11EdgeS003G012082E2LogP3 * (q11EdgeS003G012082E2LogY ^ 2)) = q11EdgeS003G012082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 3 q11EdgeS003G012082E2LogP3 q11EdgeS003G012082E2LogP4 q11EdgeS003G012082E2LogP3_exact hBridge19
theorem q11EdgeS003G012082E2LogP5_exact : (q11EdgeS003G012082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082E2LogP5 := by
  have hBridge1 : q11EdgeS003G012082E2LogP5 = N3.frac (92088795113029191090276144639004777493347701910097158069823034392818120922162395705014543081539679261293780601) (1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625) := rfl
  have hBridge2 : q11EdgeS003G012082E2LogP4 = N3.frac (9361930927468675734776945873791138803069850969746852197355399337706740094882805838707681) (1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625) := rfl
  have hBridge3 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt4 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge8 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge10 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge9.trans hBridge8
  have hInt11 : (1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9361930927468675734776945873791138803069850969746852197355399337706740094882805838707681 : Int) * (9836517255519701415321 : Int) * (1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625 : Int) = (92088795113029191090276144639004777493347701910097158069823034392818120922162395705014543081539679261293780601 : Int) * 1002662375275584056015232241616874980815928460735070445432967160535400409932414563936199000390625 * 1000664930326351590307225 := rfl
  have hBridge15 : (q11EdgeS003G012082E2LogP4 * (q11EdgeS003G012082E2LogY ^ 2)) = N3.frac (92088795113029191090276144639004777493347701910097158069823034392818120922162395705014543081539679261293780601) (1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92088795113029191090276144639004777493347701910097158069823034392818120922162395705014543081539679261293780601 : Int) * 1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625 = (92088795113029191090276144639004777493347701910097158069823034392818120922162395705014543081539679261293780601 : Int) * 1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625 := rfl
  have hBridge19 : (q11EdgeS003G012082E2LogP4 * (q11EdgeS003G012082E2LogY ^ 2)) = q11EdgeS003G012082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 4 q11EdgeS003G012082E2LogP4 q11EdgeS003G012082E2LogP5 q11EdgeS003G012082E2LogP4_exact hBridge19
theorem q11EdgeS003G012082E2LogP6_exact : (q11EdgeS003G012082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082E2LogP6 := by
  have hBridge1 : q11EdgeS003G012082E2LogP6 = N3.frac (905833022169329990633640418233650515290364407037440641425317080750920782041481354585496961771206036677246226525835539806914553987921) (1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625) := rfl
  have hBridge2 : q11EdgeS003G012082E2LogP5 = N3.frac (92088795113029191090276144639004777493347701910097158069823034392818120922162395705014543081539679261293780601) (1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625) := rfl
  have hBridge3 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hInt4 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge8 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge10 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge9.trans hBridge8
  have hInt11 : (1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92088795113029191090276144639004777493347701910097158069823034392818120922162395705014543081539679261293780601 : Int) * (9836517255519701415321 : Int) * (1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625 : Int) = (905833022169329990633640418233650515290364407037440641425317080750920782041481354585496961771206036677246226525835539806914553987921 : Int) * 1003329075895996510834004943094554707377133442297709182292565333367844302583647435315780773613176005020439827738759765625 * 1000664930326351590307225 := rfl
  have hBridge15 : (q11EdgeS003G012082E2LogP5 * (q11EdgeS003G012082E2LogY ^ 2)) = N3.frac (905833022169329990633640418233650515290364407037440641425317080750920782041481354585496961771206036677246226525835539806914553987921) (1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (905833022169329990633640418233650515290364407037440641425317080750920782041481354585496961771206036677246226525835539806914553987921 : Int) * 1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625 = (905833022169329990633640418233650515290364407037440641425317080750920782041481354585496961771206036677246226525835539806914553987921 : Int) * 1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625 := rfl
  have hBridge19 : (q11EdgeS003G012082E2LogP5 * (q11EdgeS003G012082E2LogY ^ 2)) = q11EdgeS003G012082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2LogY ^ 2) 5 q11EdgeS003G012082E2LogP5 q11EdgeS003G012082E2LogP6 q11EdgeS003G012082E2LogP5_exact hBridge19
def q11EdgeS003G012082E2LogPositive : QI := ⟨((-871495169707 : Rat) / 549755813888), ((-435747584853 : Rat) / 274877906944)⟩
theorem q11EdgeS003G012082E2LogPositive_exact : logPos q11EdgeS003G012082E2LogArgument q11EdgeS003G012082E2LogK = q11EdgeS003G012082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082E2LogArgument q11EdgeS003G012082E2LogK q11EdgeS003G012082E2LogDown q11EdgeS003G012082E2LogUp q11EdgeS003G012082E2LogY q11EdgeS003G012082E2LogH0 q11EdgeS003G012082E2LogP6 q11EdgeS003G012082E2LogPositive
    q11EdgeS003G012082E2LogDown_exact q11EdgeS003G012082E2LogUp_exact q11EdgeS003G012082E2LogY_exact q11EdgeS003G012082E2LogH0_exact q11EdgeS003G012082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E2LogDown = N3.frac (450576596027) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G012082E2LogUp = N3.frac (901153192055) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082E2LogY = N3.frac (-99179217861) (1000332409915) := rfl
  have hBridge7 : q11EdgeS003G012082E2LogH0 = N3.frac (77510985222296509949024753314255394217778323607109916064443482696163742582409892351991726885966257394860999866624361011132) (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125) := rfl
  have hBridge8 : q11EdgeS003G012082E2LogP6 = N3.frac (905833022169329990633640418233650515290364407037440641425317080750920782041481354585496961771206036677246226525835539806914553987921) (1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450576596027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450576596026 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000332409915 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000332409914 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-99179217861 : Int) * 1 < (0 : Int) * 1000332409915 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99179217860 rfl
  have hBridge16 : q11EdgeS003G012082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G012082E2LogY) = N3.frac (99179217861) (1000332409915) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99179217861) (1000332409915))
  have hInt18 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-99179217861 : Int) * (77510985222296509949024753314255394217778323607109916064443482696163742582409892351991726885966257394860999866624361011132 : Int) * (77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375 : Int) = (-7687478889982897074974280013436317540119476036432913733928863886044407494509953459979745178092858545659721407584229443372974874228652 : Int) * 1000332409915 * 77256338843991731334218380618280712468039275056923607036527530669324011298940852519315119568214552386573866735884501953125 := rfl
  have hBridge22 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogH0) = N3.frac (-7687478889982897074974280013436317540119476036432913733928863886044407494509953459979745178092858545659721407584229443372974874228652) (77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7687478889982897074974280013436317540119476036432913733928863886044407494509953459979745178092858545659721407584229443372974874228652 : Int) * (77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375 : Int) = (-15374957779965794149948560026872635080238952072865827467857727772088814989019906919959490356185717091319442815168458886745949748457304 : Int) * 1 * 77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogH0)) = N3.frac (-15374957779965794149948560026872635080238952072865827467857727772088814989019906919959490356185717091319442815168458886745949748457304) (77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1004329958123962714100626909779620764734752333921770946682697331315245739556101314767198612524549765917283518667109746992887313895398516290785546951904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99179217861 : Int) * (905833022169329990633640418233650515290364407037440641425317080750920782041481354585496961771206036677246226525835539806914553987921 : Int) * (1004329958123962714100626909779620764734752333921770946682697331315245739556101314767198612524549765917283518667109746992887313895398516290785546951904296875 : Int) = (89839810651420021973454912475530381257317963199646406959777104312800101718444575605604394522460031948330960042146000147566516424179663221456981 : Int) * 1000332409915 * 1003996219825870075314090709288643836926454337374232996569117595643652828549073807569495710098962905016438851154994617580232011466786562744140625 := rfl
  have hBridge32 : ((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) = N3.frac (89839810651420021973454912475530381257317963199646406959777104312800101718444575605604394522460031948330960042146000147566516424179663221456981) (1004329958123962714100626909779620764734752333921770946682697331315245739556101314767198612524549765917283518667109746992887313895398516290785546951904296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000332409915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-99179217861 : Int) * (-99179217861 : Int) * (1000664930326351590307225 : Int) = (9836517255519701415321 : Int) * 1000332409915 * 1000332409915 := rfl
  have hBridge37 : (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) = N3.frac (9836517255519701415321) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G012082E2LogY ^ 2) = (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogY) := pow_two q11EdgeS003G012082E2LogY
  have hBridge39 : (q11EdgeS003G012082E2LogY ^ 2) = N3.frac (9836517255519701415321) (1000664930326351590307225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1000664930326351590307225 - (9836517255519701415321 : Int) * 1) * (1000664930326351590307225 : Int) = (990828413070831888891904 : Int) * 1 * 1000664930326351590307225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2)) = N3.frac (990828413070831888891904) (1000664930326351590307225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1004329958123962714100626909779620764734752333921770946682697331315245739556101314767198612524549765917283518667109746992887313895398516290785546951904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1000664930326351590307225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (994457413714816869648368246978416598990677008693669020894597740663359174732795259841542222519735989217983166325041441772173344996048674206882201600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (990828413070831888891904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (89839810651420021973454912475530381257317963199646406959777104312800101718444575605604394522460031948330960042146000147566516424179663221456981 : Int) * 1000664930326351590307225 * (994457413714816869648368246978416598990677008693669020894597740663359174732795259841542222519735989217983166325041441772173344996048674206882201600000000000 : Int) = (89839810651420021973454912475530381257317963199646406959777104312800101718444575605604394522460031948330960042146000147566516424179663221456981 : Int) * 1004329958123962714100626909779620764734752333921770946682697331315245739556101314767198612524549765917283518667109746992887313895398516290785546951904296875 * (990828413070831888891904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) / ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2))) = N3.frac (89839810651420021973454912475530381257317963199646406959777104312800101718444575605604394522460031948330960042146000147566516424179663221456981) (994457413714816869648368246978416598990677008693669020894597740663359174732795259841542222519735989217983166325041441772173344996048674206882201600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (994457413714816869648368246978416598990677008693669020894597740663359174732795259841542222519735989217983166325041441772173344996048674206882201600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (497228706857408434824184123489208299495338504346834510447298870331679587366397629920771111259867994608991583162520720886086672498024337103441100800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (89839810651420021973454912475530381257317963199646406959777104312800101718444575605604394522460031948330960042146000147566516424179663221456981 : Int) * (497228706857408434824184123489208299495338504346834510447298870331679587366397629920771111259867994608991583162520720886086672498024337103441100800000000000 : Int) = (89839810651420021973454912475530381257317963199646406959777104312800101718444575605604394522460031948330960042146000147566516424179663221456981 : Int) * 1 * 994457413714816869648368246978416598990677008693669020894597740663359174732795259841542222519735989217983166325041441772173344996048674206882201600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) / ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2)))) = N3.frac (89839810651420021973454912475530381257317963199646406959777104312800101718444575605604394522460031948330960042146000147566516424179663221456981) (497228706857408434824184123489208299495338504346834510447298870331679587366397629920771111259867994608991583162520720886086672498024337103441100800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G012082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G012082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G012082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G012082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901153192055 : Int) * 549755813888 - (450576596027 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G012082E2LogUp - q11EdgeS003G012082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901153192054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450576596027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (901153192054 : Int) = (1 : Int) * 1099511627776 * (450576596027 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G012082E2LogUp - q11EdgeS003G012082E2LogDown) / q11EdgeS003G012082E2LogDown) = N3.frac (1) (901153192054) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (497228706857408434824184123489208299495338504346834510447298870331679587366397629920771111259867994608991583162520720886086672498024337103441100800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7657322085604089896292435501733807812228212966941251460888402603107865645442523500779875113401967116978470380702819101645734756469574791392992952320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15374957779965794149948560026872635080238952072865827467857727772088814989019906919959490356185717091319442815168458886745949748457304 : Int) * 497228706857408434824184123489208299495338504346834510447298870331679587366397629920771111259867994608991583162520720886086672498024337103441100800000000000 - (89839810651420021973454912475530381257317963199646406959777104312800101718444575605604394522460031948330960042146000147566516424179663221456981 : Int) * 77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375) * (7657322085604089896292435501733807812228212966941251460888402603107865645442523500779875113401967116978470380702819101645734756469574791392992952320000000000 : Int) = (-1523394501816838364390678656528818570130296018233050234331006890470453708006464131476790203924336852260145455237314977657931991308302791606849116229411964189 : Int) * 77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375 * 497228706857408434824184123489208299495338504346834510447298870331679587366397629920771111259867994608991583162520720886086672498024337103441100800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) / ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2))))) = N3.frac (-1523394501816838364390678656528818570130296018233050234331006890470453708006464131476790203924336852260145455237314977657931991308302791606849116229411964189) (7657322085604089896292435501733807812228212966941251460888402603107865645442523500779875113401967116978470380702819101645734756469574791392992952320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G012082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7657322085604089896292435501733807812228212966941251460888402603107865645442523500779875113401967116978470380702819101645734756469574791392992952320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1523394501816838364390678656528818570130296018233050234331006890470453708006464131476790203924336852260145455237314977657931991308302791606849116229411964189 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 7657322085604089896292435501733807812228212966941251460888402603107865645442523500779875113401967116978470380702819101645734756469574791392992952320000000000) * (373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000 : Int) = (-592709811053153737774785219926644395391039886179761635425224497908144949484920660122517523510531823671649600453390035717952021416496646434363166859827215001798410249 : Int) * 7657322085604089896292435501733807812228212966941251460888402603107865645442523500779875113401967116978470380702819101645734756469574791392992952320000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) / ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2))))) + ((q11EdgeS003G012082E2LogK : Rat) * L2.hi)) = N3.frac (-592709811053153737774785219926644395391039886179761635425224497908144949484920660122517523510531823671649600453390035717952021416496646434363166859827215001798410249) (373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (497228706857408434824184123489208299495338504346834510447298870331679587366397629920771111259867994608991583162520720886086672498024337103441100800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15374957779965794149948560026872635080238952072865827467857727772088814989019906919959490356185717091319442815168458886745949748457304 : Int) * 497228706857408434824184123489208299495338504346834510447298870331679587366397629920771111259867994608991583162520720886086672498024337103441100800000000000 + (89839810651420021973454912475530381257317963199646406959777104312800101718444575605604394522460031948330960042146000147566516424179663221456981 : Int) * 77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375) * (38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000 : Int) = (-7616972509070356491113074599260180794130248412451624205322288905680462865968149441719310554978421184544268431266531920443169472518788714504921913010955445871 : Int) * 77282019617020073823891890986773472807116915432561940632904036187688961186644192487691092642968437422634450802067398647869055615234375 * 497228706857408434824184123489208299495338504346834510447298870331679587366397629920771111259867994608991583162520720886086672498024337103441100800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) / ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2))))) = N3.frac (-7616972509070356491113074599260180794130248412451624205322288905680462865968149441719310554978421184544268431266531920443169472518788714504921913010955445871) (38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901153192054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7616972509070356491113074599260180794130248412451624205322288905680462865968149441719310554978421184544268431266531920443169472518788714504921913010955445871 : Int) * 901153192054 + (1 : Int) * 38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000) * (38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000 : Int) = (-7616972509027870251519611346517893263221091390465459409439888748430847969720786292136353734661882032486405308950955920909371015382098511118318802610955445871 : Int) * 38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000 * 901153192054 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) / ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2))))) + ((q11EdgeS003G012082E2LogUp - q11EdgeS003G012082E2LogDown) / q11EdgeS003G012082E2LogDown)) = N3.frac (-7616972509027870251519611346517893263221091390465459409439888748430847969720786292136353734661882032486405308950955920909371015382098511118318802610955445871) (38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G012082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7616972509027870251519611346517893263221091390465459409439888748430847969720786292136353734661882032486405308950955920909371015382098511118318802610955445871 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000) * (373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000 : Int) = (-592709811052603722437770032846739703141105188370024039328179304220734470139994699270186703770158508595261702813061533388361458477371220282679728128374088800744407031 : Int) * 38286610428020449481462177508669039061141064834706257304442013015539328227212617503899375567009835584892351903514095508228673782347873956964964761600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) / ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2))))) + ((q11EdgeS003G012082E2LogUp - q11EdgeS003G012082E2LogDown) / q11EdgeS003G012082E2LogDown)) + ((q11EdgeS003G012082E2LogK : Rat) * L2.lo)) = N3.frac (-592709811052603722437770032846739703141105188370024039328179304220734470139994699270186703770158508595261702813061533388361458477371220282679728128374088800744407031) (373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1742990339414 : Int) * 373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000 ≤ (-592709811053153737774785219926644395391039886179761635425224497908144949484920660122517523510531823671649600453390035717952021416496646434363166859827215001798410249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14144907455143890670683968796325029059057402917977974747100630223692752409264024916547128341141742849757386319277906317260485251715477369853787267903179712968523776 rfl
  have hInt115 : (-592709811053153737774785219926644395391039886179761635425224497908144949484920660122517523510531823671649600453390035717952021416496646434363166859827215001798410249 : Int) * 1099511627776 < ((-1742990339414 : Int)+1) * 373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359747772505993311296720108436771055522398308358450319241590903131183499809609192894970211180438682783956987738476932630285157154025479241132196732096820287031476223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) / ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2))))) + ((q11EdgeS003G012082E2LogK : Rat) * L2.hi))) = N3.frac (-1742990339414) 1099511627776 := root129_rdn_cert (-1742990339414 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1742990339412 : Int)-1) * 373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000 < (-592709811052603722437770032846739703141105188370024039328179304220734470139994699270186703770158508595261702813061533388361458477371220282679728128374088800744407031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245000485997340260162452246229260362964847919728935055840304959688785883137502783495327154372140434120103992037850976175690948713111723040059122432745304817290706943 rfl
  have hInt119 : (-592709811052603722437770032846739703141105188370024039328179304220734470139994699270186703770158508595261702813061533388361458477371220282679728128374088800744407031 : Int) * 1099511627776 ≤ (-1742990339412 : Int) * 373892679961137201967404077233096084581455711276428293988691533354876252218873217811517339521580425633714374057754838947545642405740956610985984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128892193963796941804951831003835721616607791547493238148386573666090369081370434316190185149439991513610382019903862771854693692629233570926861567254695182709293056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) / ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2))))) + ((q11EdgeS003G012082E2LogUp - q11EdgeS003G012082E2LogDown) / q11EdgeS003G012082E2LogDown)) + ((q11EdgeS003G012082E2LogK : Rat) * L2.lo))) = N3.frac (-1742990339412) 1099511627776 := root129_rup_cert (-1742990339412 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G012082E2LogPositive.lo = N3.frac (-871495169707) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G012082E2LogPositive.hi = N3.frac (-435747584853) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1742990339414 : Int) * 549755813888 = (-871495169707 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) / ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2))))) + ((q11EdgeS003G012082E2LogK : Rat) * L2.hi))) = q11EdgeS003G012082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1742990339412 : Int) * 274877906944 = (-435747584853 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G012082E2LogY * q11EdgeS003G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082E2LogY) * q11EdgeS003G012082E2LogP6) / ((1 : Rat) - (q11EdgeS003G012082E2LogY ^ 2))))) + ((q11EdgeS003G012082E2LogUp - q11EdgeS003G012082E2LogDown) / q11EdgeS003G012082E2LogDown)) + ((q11EdgeS003G012082E2LogK : Rat) * L2.lo))) = q11EdgeS003G012082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G012082E2LogValue : QI := ⟨((-871495169707 : Rat) / 549755813888), ((-435747584853 : Rat) / 274877906944)⟩
theorem q11EdgeS003G012082E2LogValue_exact : logI q11EdgeS003G012082E2LogArgument = q11EdgeS003G012082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082E2LogArgument q11EdgeS003G012082E2LogK q11EdgeS003G012082E2LogPositive q11EdgeS003G012082E2LogValue q11EdgeS003G012082E2LogK_exact q11EdgeS003G012082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E2LogArgument = N3.frac (5252831394753161268724340821787633193691841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (5252831394753161268724340821787633193691841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5252831394753161268724340821787633193691840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082E2LogPositive.lo = N3.frac (-871495169707) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G012082E2LogPositive.hi = N3.frac (-435747584853) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G012082E2LogValue.lo = N3.frac (-871495169707) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G012082E2LogValue.hi = N3.frac (-435747584853) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-871495169707 : Int) * 549755813888 = (-871495169707 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G012082E2LogPositive.lo = q11EdgeS003G012082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-435747584853 : Int) * 274877906944 = (-435747584853 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G012082E2LogPositive.hi = q11EdgeS003G012082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082E2AtanMagnitude : Rat := ((1896051104599651066721 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082E2AtanReduced : Rat := ((1287564213350000000000 : Rat) / 1896051104599651066721)
def q11EdgeS003G012082E2AtanRatio : Rat := ((-537896460398953200163 : Rat) / 11446897058448604266884)
def q11EdgeS003G012082E2AtanDown : Rat := ((-25833350721 : Rat) / 549755813888)
def q11EdgeS003G012082E2AtanUp : Rat := ((-51666701441 : Rat) / 1099511627776)
def q11EdgeS003G012082E2AtanIndex : Nat := 3
theorem q11EdgeS003G012082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082E2AtanArgument = q11EdgeS003G012082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082E2AtanArgument = N3.frac (1896051104599651066721) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (1896051104599651066721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1896051104599651066721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082E2AtanMagnitude = N3.frac (1896051104599651066721) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1896051104599651066721 : Int) * 1287564213350000000000 = (1896051104599651066721 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082E2AtanArgument = q11EdgeS003G012082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082E2AtanMagnitude = q11EdgeS003G012082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G012082E2AtanMagnitude = N3.frac (1896051104599651066721) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (1896051104599651066721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608486891249651066720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1896051104599651066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1896051104599651066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (1896051104599651066721 : Int) = (1287564213350000000000 : Int) * 1 * (1896051104599651066721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082E2AtanMagnitude) = N3.frac (1287564213350000000000) (1896051104599651066721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082E2AtanReduced = N3.frac (1287564213350000000000) (1896051104599651066721) := rfl
  have hInt14 : (1896051104599651066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1896051104599651066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 1896051104599651066721 = (1287564213350000000000 : Int) * 1896051104599651066721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082E2AtanMagnitude) = q11EdgeS003G012082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082E2AtanIndex_exact : atIdx q11EdgeS003G012082E2AtanReduced = q11EdgeS003G012082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G012082E2AtanReduced = N3.frac (1287564213350000000000) (1896051104599651066721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1896051104599651066721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1896051104599651066720 rfl
  have hInt12 : (1 : Int) * 1896051104599651066721 ≤ (1287564213350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8404462602200348933279 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G012082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1896051104599651066721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1896051104599651066720 rfl
  have hInt24 : (3 : Int) * 1896051104599651066721 ≤ (1287564213350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4612360393001046799837 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G012082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1896051104599651066721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1896051104599651066720 rfl
  have hInt36 : (5 : Int) * 1896051104599651066721 ≤ (1287564213350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 820258183801744666395 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G012082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G012082E2AtanIndex]
theorem q11EdgeS003G012082E2AtanRatio_exact : (q11EdgeS003G012082E2AtanReduced - (q11EdgeS003G012082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082E2AtanReduced * ((q11EdgeS003G012082E2AtanIndex : Rat) / 4)) = q11EdgeS003G012082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G012082E2AtanReduced = N3.frac (1287564213350000000000) (1896051104599651066721) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G012082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G012082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G012082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1896051104599651066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7584204418398604266884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 4 - (3 : Int) * 1896051104599651066721) * (7584204418398604266884 : Int) = (-537896460398953200163 : Int) * 1896051104599651066721 * 4 := rfl
  have hBridge16 : (q11EdgeS003G012082E2AtanReduced - ((q11EdgeS003G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-537896460398953200163) (7584204418398604266884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1896051104599651066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1896051104599651066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (3 : Int) * (1896051104599651066721 : Int) = (965673160012500000000 : Int) * 1896051104599651066721 * 4 := rfl
  have hBridge22 : (q11EdgeS003G012082E2AtanReduced * ((q11EdgeS003G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (965673160012500000000) (1896051104599651066721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1896051104599651066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1896051104599651066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1896051104599651066721 + (965673160012500000000 : Int) * 1) * (1896051104599651066721 : Int) = (2861724264612151066721 : Int) * 1 * 1896051104599651066721 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082E2AtanReduced * ((q11EdgeS003G012082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2861724264612151066721) (1896051104599651066721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7584204418398604266884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1896051104599651066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11446897058448604266884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2861724264612151066721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-537896460398953200163 : Int) * 1896051104599651066721 * (11446897058448604266884 : Int) = (-537896460398953200163 : Int) * 7584204418398604266884 * (2861724264612151066721 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082E2AtanReduced - ((q11EdgeS003G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082E2AtanReduced * ((q11EdgeS003G012082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-537896460398953200163) (11446897058448604266884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082E2AtanRatio = N3.frac (-537896460398953200163) (11446897058448604266884) := rfl
  have hInt35 : (11446897058448604266884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11446897058448604266884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-537896460398953200163 : Int) * 11446897058448604266884 = (-537896460398953200163 : Int) * 11446897058448604266884 := rfl
  have hBridge38 : ((q11EdgeS003G012082E2AtanReduced - ((q11EdgeS003G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082E2AtanReduced * ((q11EdgeS003G012082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082E2AtanDown_exact : rdn q11EdgeS003G012082E2AtanRatio = q11EdgeS003G012082E2AtanDown := by
  have hBridge1 : q11EdgeS003G012082E2AtanRatio = N3.frac (-537896460398953200163) (11446897058448604266884) := rfl
  have hInt2 : 0 < (11446897058448604266884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-51666701442 : Int) * 11446897058448604266884 ≤ (-537896460398953200163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7970304881038437119240 rfl
  have hInt4 : (-537896460398953200163 : Int) * 1099511627776 < ((-51666701442 : Int)+1) * 11446897058448604266884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3476592177410167147643 rfl
  have hBridge5 : (rdn q11EdgeS003G012082E2AtanRatio) = N3.frac (-51666701442) 1099511627776 := root129_rdn_cert (-51666701442 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51666701442 : Int) * 549755813888 = (-25833350721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082E2AtanRatio) = q11EdgeS003G012082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082E2AtanUp_exact : rup q11EdgeS003G012082E2AtanRatio = q11EdgeS003G012082E2AtanUp := by
  have hBridge1 : q11EdgeS003G012082E2AtanRatio = N3.frac (-537896460398953200163) (11446897058448604266884) := rfl
  have hInt2 : 0 < (11446897058448604266884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-51666701441 : Int)-1) * 11446897058448604266884 < (-537896460398953200163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7970304881038437119239 rfl
  have hInt4 : (-537896460398953200163 : Int) * 1099511627776 ≤ (-51666701441 : Int) * 11446897058448604266884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3476592177410167147644 rfl
  have hBridge5 : (rup q11EdgeS003G012082E2AtanRatio) = N3.frac (-51666701441) 1099511627776 := root129_rup_cert (-51666701441 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082E2AtanUp = N3.frac (-51666701441) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51666701441 : Int) * 1099511627776 = (-51666701441 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082E2AtanRatio) = q11EdgeS003G012082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082E2AtanH0 : Rat := ((970151783543154297961733179492206971762531848281676054754470373464196797258143464392573815554135219285138508498994938973 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G012082E2AtanH1 : Rat := ((3208075044163576994886607642131770924050255290514577539774453491665469943497254574489316496851561 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G012082E2AtanH2 : Rat := ((2122390854603834858245352458872346849181274843246346336221214863659749213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G012082E2AtanH3 : Rat := ((1003059856612418403232612105759601731584955698951 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G012082E2AtanH4 : Rat := ((3318539745854962509463415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G012082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082E2AtanP1 : Rat := ((667362009474191219841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G012082E2AtanP2 : Rat := ((445372051689430491471358154112295592065281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G012082E2AtanP3 : Rat := ((297224387379101693327882893324296667934041904607731917894440321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G012082E2AtanP4 : Rat := ((198356264426052745492387980275572792787912797520217369735008099299840001086965608961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G012082E2AtanP5 : Rat := ((132375435219164591163059641849801203167602305416993978639497517194132722032965540641676350687431990595201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G012082E2AtanP6 : Rat := ((88342336452882305963802059836269107703142044489511494702606366727603681650135114499265985654147714910077119646874201830583041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G012082E2AtanH6_exact : hsum (-q11EdgeS003G012082E2AtanDown ^ 2) 6 0 = q11EdgeS003G012082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge8 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (-667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082E2AtanH5_exact : hsum (-q11EdgeS003G012082E2AtanDown ^ 2) 5 1 = q11EdgeS003G012082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge8 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (-667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-667362009474191219841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH6)) = q11EdgeS003G012082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E2AtanDown ^ 2) 5 0 q11EdgeS003G012082E2AtanH6 q11EdgeS003G012082E2AtanH5 q11EdgeS003G012082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9356ba8bd1ab1fe0 : q11EdgeS003G012082E2AtanH4 = N3.frac (3318539745854962509463415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanH4_exact : hsum (-q11EdgeS003G012082E2AtanDown ^ 2) 4 2 = q11EdgeS003G012082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge8 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (-667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E2AtanH4 = N3.frac (3318539745854962509463415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9356ba8bd1ab1fe0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-667362009474191219841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-667362009474191219841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH5) = N3.frac (-667362009474191219841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-667362009474191219841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318539745854962509463415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH5)) = N3.frac (3318539745854962509463415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318539745854962509463415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318539745854962509463415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH5)) = q11EdgeS003G012082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E2AtanDown ^ 2) 4 1 q11EdgeS003G012082E2AtanH5 q11EdgeS003G012082E2AtanH4 q11EdgeS003G012082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_595c7fc438141338 : q11EdgeS003G012082E2AtanH3 = N3.frac (1003059856612418403232612105759601731584955698951) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanH3_exact : hsum (-q11EdgeS003G012082E2AtanDown ^ 2) 3 3 = q11EdgeS003G012082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge8 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (-667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E2AtanH3 = N3.frac (1003059856612418403232612105759601731584955698951) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_595c7fc438141338
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E2AtanH4 = N3.frac (3318539745854962509463415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9356ba8bd1ab1fe0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-667362009474191219841 : Int) * (3318539745854962509463415 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-246074150368193290345888104691834918356846335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH4) = N3.frac (-246074150368193290345888104691834918356846335) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-246074150368193290345888104691834918356846335 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003059856612418403232612105759601731584955698951 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH4)) = N3.frac (1003059856612418403232612105759601731584955698951) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003059856612418403232612105759601731584955698951 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003059856612418403232612105759601731584955698951 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH4)) = q11EdgeS003G012082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E2AtanDown ^ 2) 3 2 q11EdgeS003G012082E2AtanH4 q11EdgeS003G012082E2AtanH3 q11EdgeS003G012082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0861abe312dd6d00 : q11EdgeS003G012082E2AtanH2 = N3.frac (2122390854603834858245352458872346849181274843246346336221214863659749213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanH2_exact : hsum (-q11EdgeS003G012082E2AtanDown ^ 2) 2 4 = q11EdgeS003G012082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge8 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (-667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E2AtanH2 = N3.frac (2122390854603834858245352458872346849181274843246346336221214863659749213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0861abe312dd6d00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E2AtanH3 = N3.frac (1003059856612418403232612105759601731584955698951) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_595c7fc438141338
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-667362009474191219841 : Int) * (1003059856612418403232612105759601731584955698951 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-669404041531757656910469341795398034733344036426544553768519454086791 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH3) = N3.frac (-669404041531757656910469341795398034733344036426544553768519454086791) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-669404041531757656910469341795398034733344036426544553768519454086791 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122390854603834858245352458872346849181274843246346336221214863659749213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH3)) = N3.frac (2122390854603834858245352458872346849181274843246346336221214863659749213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122390854603834858245352458872346849181274843246346336221214863659749213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122390854603834858245352458872346849181274843246346336221214863659749213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH3)) = q11EdgeS003G012082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E2AtanDown ^ 2) 2 3 q11EdgeS003G012082E2AtanH3 q11EdgeS003G012082E2AtanH2 q11EdgeS003G012082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_23452c8eb29cda3e : q11EdgeS003G012082E2AtanH1 = N3.frac (3208075044163576994886607642131770924050255290514577539774453491665469943497254574489316496851561) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanH1_exact : hsum (-q11EdgeS003G012082E2AtanDown ^ 2) 1 5 = q11EdgeS003G012082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge8 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (-667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E2AtanH1 = N3.frac (3208075044163576994886607642131770924050255290514577539774453491665469943497254574489316496851561) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_23452c8eb29cda3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E2AtanH2 = N3.frac (2122390854603834858245352458872346849181274843246346336221214863659749213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0861abe312dd6d00
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-667362009474191219841 : Int) * (2122390854603834858245352458872346849181274843246346336221214863659749213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1416403025618061238426823554094020267156102520285763342904850449471730325845625897884609735133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH2) = N3.frac (-1416403025618061238426823554094020267156102520285763342904850449471730325845625897884609735133) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1416403025618061238426823554094020267156102520285763342904850449471730325845625897884609735133 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3208075044163576994886607642131770924050255290514577539774453491665469943497254574489316496851561 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH2)) = N3.frac (3208075044163576994886607642131770924050255290514577539774453491665469943497254574489316496851561) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3208075044163576994886607642131770924050255290514577539774453491665469943497254574489316496851561 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3208075044163576994886607642131770924050255290514577539774453491665469943497254574489316496851561 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH2)) = q11EdgeS003G012082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E2AtanDown ^ 2) 1 4 q11EdgeS003G012082E2AtanH2 q11EdgeS003G012082E2AtanH1 q11EdgeS003G012082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8e9dffad01c333de : q11EdgeS003G012082E2AtanH0 = N3.frac (970151783543154297961733179492206971762531848281676054754470373464196797258143464392573815554135219285138508498994938973) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanH0_exact : hsum (-q11EdgeS003G012082E2AtanDown ^ 2) 0 6 = q11EdgeS003G012082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge8 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (-667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E2AtanH0 = N3.frac (970151783543154297961733179492206971762531848281676054754470373464196797258143464392573815554135219285138508498994938973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e9dffad01c333de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E2AtanH1 = N3.frac (3208075044163576994886607642131770924050255290514577539774453491665469943497254574489316496851561) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_23452c8eb29cda3e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-667362009474191219841 : Int) * (3208075044163576994886607642131770924050255290514577539774453491665469943497254574489316496851561 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-713649136005669828822368575331672394632927342592551143775576016417787191547805072673704966229102104336805182165007267 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH1) = N3.frac (-713649136005669828822368575331672394632927342592551143775576016417787191547805072673704966229102104336805182165007267) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-713649136005669828822368575331672394632927342592551143775576016417787191547805072673704966229102104336805182165007267 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970151783543154297961733179492206971762531848281676054754470373464196797258143464392573815554135219285138508498994938973 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH1)) = N3.frac (970151783543154297961733179492206971762531848281676054754470373464196797258143464392573815554135219285138508498994938973) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970151783543154297961733179492206971762531848281676054754470373464196797258143464392573815554135219285138508498994938973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970151783543154297961733179492206971762531848281676054754470373464196797258143464392573815554135219285138508498994938973 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082E2AtanDown ^ 2)) * q11EdgeS003G012082E2AtanH1)) = q11EdgeS003G012082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E2AtanDown ^ 2) 0 5 q11EdgeS003G012082E2AtanH1 q11EdgeS003G012082E2AtanH0 q11EdgeS003G012082E2AtanH1_exact hBridge33
theorem q11EdgeS003G012082E2AtanP0_exact : (q11EdgeS003G012082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G012082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3975206758f75deb : q11EdgeS003G012082E2AtanP1 = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanP1_exact : (q11EdgeS003G012082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G012082E2AtanP1 = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3975206758f75deb
  have hBridge2 : q11EdgeS003G012082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge10 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (667362009474191219841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E2AtanP0 * (q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (667362009474191219841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (667362009474191219841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E2AtanP0 * (q11EdgeS003G012082E2AtanDown ^ 2)) = q11EdgeS003G012082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2AtanDown ^ 2) 0 q11EdgeS003G012082E2AtanP0 q11EdgeS003G012082E2AtanP1 q11EdgeS003G012082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c302e233612b87ac : q11EdgeS003G012082E2AtanP2 = N3.frac (445372051689430491471358154112295592065281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanP2_exact : (q11EdgeS003G012082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G012082E2AtanP2 = N3.frac (445372051689430491471358154112295592065281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c302e233612b87ac
  have hBridge2 : q11EdgeS003G012082E2AtanP1 = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3975206758f75deb
  have hBridge3 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge10 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (667362009474191219841 : Int) * (667362009474191219841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (445372051689430491471358154112295592065281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E2AtanP1 * (q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (445372051689430491471358154112295592065281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (445372051689430491471358154112295592065281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (445372051689430491471358154112295592065281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E2AtanP1 * (q11EdgeS003G012082E2AtanDown ^ 2)) = q11EdgeS003G012082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2AtanDown ^ 2) 1 q11EdgeS003G012082E2AtanP1 q11EdgeS003G012082E2AtanP2 q11EdgeS003G012082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_18aab94c1c2f0182 : q11EdgeS003G012082E2AtanP3 = N3.frac (297224387379101693327882893324296667934041904607731917894440321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanP3_exact : (q11EdgeS003G012082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G012082E2AtanP3 = N3.frac (297224387379101693327882893324296667934041904607731917894440321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_18aab94c1c2f0182
  have hBridge2 : q11EdgeS003G012082E2AtanP2 = N3.frac (445372051689430491471358154112295592065281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c302e233612b87ac
  have hBridge3 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge10 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (445372051689430491471358154112295592065281 : Int) * (667362009474191219841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (297224387379101693327882893324296667934041904607731917894440321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E2AtanP2 * (q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (297224387379101693327882893324296667934041904607731917894440321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (297224387379101693327882893324296667934041904607731917894440321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (297224387379101693327882893324296667934041904607731917894440321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E2AtanP2 * (q11EdgeS003G012082E2AtanDown ^ 2)) = q11EdgeS003G012082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2AtanDown ^ 2) 2 q11EdgeS003G012082E2AtanP2 q11EdgeS003G012082E2AtanP3 q11EdgeS003G012082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2ff986cc234d750c : q11EdgeS003G012082E2AtanP4 = N3.frac (198356264426052745492387980275572792787912797520217369735008099299840001086965608961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanP4_exact : (q11EdgeS003G012082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G012082E2AtanP4 = N3.frac (198356264426052745492387980275572792787912797520217369735008099299840001086965608961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2ff986cc234d750c
  have hBridge2 : q11EdgeS003G012082E2AtanP3 = N3.frac (297224387379101693327882893324296667934041904607731917894440321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_18aab94c1c2f0182
  have hBridge3 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge10 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (297224387379101693327882893324296667934041904607731917894440321 : Int) * (667362009474191219841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (198356264426052745492387980275572792787912797520217369735008099299840001086965608961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E2AtanP3 * (q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (198356264426052745492387980275572792787912797520217369735008099299840001086965608961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198356264426052745492387980275572792787912797520217369735008099299840001086965608961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (198356264426052745492387980275572792787912797520217369735008099299840001086965608961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E2AtanP3 * (q11EdgeS003G012082E2AtanDown ^ 2)) = q11EdgeS003G012082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2AtanDown ^ 2) 3 q11EdgeS003G012082E2AtanP3 q11EdgeS003G012082E2AtanP4 q11EdgeS003G012082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4c4c3894db0fdfa5 : q11EdgeS003G012082E2AtanP5 = N3.frac (132375435219164591163059641849801203167602305416993978639497517194132722032965540641676350687431990595201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanP5_exact : (q11EdgeS003G012082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G012082E2AtanP5 = N3.frac (132375435219164591163059641849801203167602305416993978639497517194132722032965540641676350687431990595201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4c4c3894db0fdfa5
  have hBridge2 : q11EdgeS003G012082E2AtanP4 = N3.frac (198356264426052745492387980275572792787912797520217369735008099299840001086965608961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2ff986cc234d750c
  have hBridge3 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge10 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198356264426052745492387980275572792787912797520217369735008099299840001086965608961 : Int) * (667362009474191219841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (132375435219164591163059641849801203167602305416993978639497517194132722032965540641676350687431990595201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E2AtanP4 * (q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (132375435219164591163059641849801203167602305416993978639497517194132722032965540641676350687431990595201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132375435219164591163059641849801203167602305416993978639497517194132722032965540641676350687431990595201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (132375435219164591163059641849801203167602305416993978639497517194132722032965540641676350687431990595201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E2AtanP4 * (q11EdgeS003G012082E2AtanDown ^ 2)) = q11EdgeS003G012082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2AtanDown ^ 2) 4 q11EdgeS003G012082E2AtanP4 q11EdgeS003G012082E2AtanP5 q11EdgeS003G012082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d7cd97823ff93b1f : q11EdgeS003G012082E2AtanP6 = N3.frac (88342336452882305963802059836269107703142044489511494702606366727603681650135114499265985654147714910077119646874201830583041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanP6_exact : (q11EdgeS003G012082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G012082E2AtanP6 = N3.frac (88342336452882305963802059836269107703142044489511494702606366727603681650135114499265985654147714910077119646874201830583041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d7cd97823ff93b1f
  have hBridge2 : q11EdgeS003G012082E2AtanP5 = N3.frac (132375435219164591163059641849801203167602305416993978639497517194132722032965540641676350687431990595201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4c4c3894db0fdfa5
  have hBridge3 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25833350721 : Int) * (-25833350721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (667362009474191219841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E2AtanDown ^ 2) = (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanDown) := pow_two q11EdgeS003G012082E2AtanDown
  have hBridge10 : (q11EdgeS003G012082E2AtanDown ^ 2) = N3.frac (667362009474191219841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132375435219164591163059641849801203167602305416993978639497517194132722032965540641676350687431990595201 : Int) * (667362009474191219841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (88342336452882305963802059836269107703142044489511494702606366727603681650135114499265985654147714910077119646874201830583041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E2AtanP5 * (q11EdgeS003G012082E2AtanDown ^ 2)) = N3.frac (88342336452882305963802059836269107703142044489511494702606366727603681650135114499265985654147714910077119646874201830583041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88342336452882305963802059836269107703142044489511494702606366727603681650135114499265985654147714910077119646874201830583041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (88342336452882305963802059836269107703142044489511494702606366727603681650135114499265985654147714910077119646874201830583041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E2AtanP5 * (q11EdgeS003G012082E2AtanDown ^ 2)) = q11EdgeS003G012082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E2AtanDown ^ 2) 5 q11EdgeS003G012082E2AtanP5 q11EdgeS003G012082E2AtanP6 q11EdgeS003G012082E2AtanP5_exact hBridge19
def q11EdgeS003G012082E2AtanSeries : QI := ⟨((-98469887245596934090820596322213156912547869921226141652499728126085034564905723909378433772681139193614320584834521980948413369083251038290752385452487361 : Rat) / (5005 * 2 ^ 507)), ((-98469887243689662864020211072407765890636011757206470550927789393612177155207713107958161366450033694649760693768166809191972502902370019829563473877650751 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G012082E2AtanShifted : QI := ⟨((119304059897408446314301530877165198789986041270938808540244159406406665119610471152559356720196928768907948990481870101935812544546531748316794215037673066245091497145103 : Rat) / (477313995361328125 * 2 ^ 507)), ((119304059897590337872843539297045872708664049160819494749202595255868209770301750238050287235634989167563361477799338975054555002079448876150402256305868469173032284261617 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G012082E2AtanPositive : QI := ⟨((194842166481268398699055449253645838132935245733005463989509730138454397030163495701194042567152111411411747381763555643139743167676032018585705762067272591800884270265103 : Rat) / (477313995361328125 * 2 ^ 507)), ((194842166481450290258597416169163730683169406847533497229525556944974385239897979943992172157968919133504096320014322264460401387785758115865183698905057618278135926557937 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G012082E2AtanValue : QI := ⟨((535600298817 : Rat) / 549755813888), ((267800149409 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c564cf118d84f10a : q11EdgeS003G012082E2AtanSeries.lo = N3.frac (-98469887245596934090820596322213156912547869921226141652499728126085034564905723909378433772681139193614320584834521980948413369083251038290752385452487361) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a428465bcb80d50 : q11EdgeS003G012082E2AtanSeries.hi = N3.frac (-98469887243689662864020211072407765890636011757206470550927789393612177155207713107958161366450033694649760693768166809191972502902370019829563473877650751) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanSeries_exact : atser q11EdgeS003G012082E2AtanRatio = q11EdgeS003G012082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082E2AtanRatio q11EdgeS003G012082E2AtanDown q11EdgeS003G012082E2AtanUp q11EdgeS003G012082E2AtanH0 q11EdgeS003G012082E2AtanP6 q11EdgeS003G012082E2AtanSeries
    q11EdgeS003G012082E2AtanDown_exact q11EdgeS003G012082E2AtanUp_exact q11EdgeS003G012082E2AtanH0_exact q11EdgeS003G012082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E2AtanDown = N3.frac (-25833350721) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G012082E2AtanUp = N3.frac (-51666701441) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082E2AtanH0 = N3.frac (970151783543154297961733179492206971762531848281676054754470373464196797258143464392573815554135219285138508498994938973) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e9dffad01c333de
  have hBridge7 : q11EdgeS003G012082E2AtanP6 = N3.frac (88342336452882305963802059836269107703142044489511494702606366727603681650135114499265985654147714910077119646874201830583041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d7cd97823ff93b1f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-25833350721 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25833350720 rfl
  have hBridge11 : q11EdgeS003G012082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-25833350721 : Int) * (970151783543154297961733179492206971762531848281676054754470373464196797258143464392573815554135219285138508498994938973 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-25062271276873981017863988662844627387862828763592898720179832700304447600134551288987334605091140081651225993117375534493500549533 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanH0) = N3.frac (-25062271276873981017863988662844627387862828763592898720179832700304447600134551288987334605091140081651225993117375534493500549533) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G012082E2AtanDown) = N3.frac (25833350721) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-25833350721) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (25833350721 : Int) * (88342336452882305963802059836269107703142044489511494702606366727603681650135114499265985654147714910077119646874201830583041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2282178561099891701298128542372567695432991188978535848613363864481730979958772429897030504469352527612743208995180927256391922067722561 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G012082E2AtanDown) * q11EdgeS003G012082E2AtanP6) = N3.frac (2282178561099891701298128542372567695432991188978535848613363864481730979958772429897030504469352527612743208995180927256391922067722561) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2282178561099891701298128542372567695432991188978535848613363864481730979958772429897030504469352527612743208995180927256391922067722561 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2282178561099891701298128542372567695432991188978535848613363864481730979958772429897030504469352527612743208995180927256391922067722561 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G012082E2AtanDown) * q11EdgeS003G012082E2AtanP6) / (13 : Rat)) = N3.frac (2282178561099891701298128542372567695432991188978535848613363864481730979958772429897030504469352527612743208995180927256391922067722561) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-25062271276873981017863988662844627387862828763592898720179832700304447600134551288987334605091140081651225993117375534493500549533 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2282178561099891701298128542372567695432991188978535848613363864481730979958772429897030504469352527612743208995180927256391922067722561 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-98469887245596934090820596322213156912547869921226141652499728126085034564905723909378433772681139193614320584834521980948413369083251038290752385452487361 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanH0) - (((-q11EdgeS003G012082E2AtanDown) * q11EdgeS003G012082E2AtanP6) / (13 : Rat))) = N3.frac (-98469887245596934090820596322213156912547869921226141652499728126085034564905723909378433772681139193614320584834521980948413369083251038290752385452487361) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-25062271276873981017863988662844627387862828763592898720179832700304447600134551288987334605091140081651225993117375534493500549533 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2282178561099891701298128542372567695432991188978535848613363864481730979958772429897030504469352527612743208995180927256391922067722561 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-98469887245596932333543104275296546912988892294349016169096512612612431132615548258445579204426368172900832143433075719136142442793937050868972393306115391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanH0) + (((-q11EdgeS003G012082E2AtanDown) * q11EdgeS003G012082E2AtanP6) / (13 : Rat))) = N3.frac (-98469887245596932333543104275296546912988892294349016169096512612612431132615548258445579204426368172900832143433075719136142442793937050868972393306115391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-51666701441 : Int) * 549755813888 - (-25833350721 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G012082E2AtanUp - q11EdgeS003G012082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-98469887245596932333543104275296546912988892294349016169096512612612431132615548258445579204426368172900832143433075719136142442793937050868972393306115391 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-98469887243689662864020211072407765890636011757206470550927789393612177155207713107958161366450033694649760693768166809191972502902370019829563473877650751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanH0) + (((-q11EdgeS003G012082E2AtanDown) * q11EdgeS003G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G012082E2AtanUp - q11EdgeS003G012082E2AtanDown)) = N3.frac (-98469887243689662864020211072407765890636011757206470550927789393612177155207713107958161366450033694649760693768166809191972502902370019829563473877650751) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G012082E2AtanSeries.lo = N3.frac (-98469887245596934090820596322213156912547869921226141652499728126085034564905723909378433772681139193614320584834521980948413369083251038290752385452487361) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c564cf118d84f10a
  have hBridge53 : q11EdgeS003G012082E2AtanSeries.hi = N3.frac (-98469887243689662864020211072407765890636011757206470550927789393612177155207713107958161366450033694649760693768166809191972502902370019829563473877650751) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a428465bcb80d50
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-98469887245596934090820596322213156912547869921226141652499728126085034564905723909378433772681139193614320584834521980948413369083251038290752385452487361 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-98469887245596934090820596322213156912547869921226141652499728126085034564905723909378433772681139193614320584834521980948413369083251038290752385452487361 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanH0) - (((-q11EdgeS003G012082E2AtanDown) * q11EdgeS003G012082E2AtanP6) / (13 : Rat))) = q11EdgeS003G012082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-98469887243689662864020211072407765890636011757206470550927789393612177155207713107958161366450033694649760693768166809191972502902370019829563473877650751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-98469887243689662864020211072407765890636011757206470550927789393612177155207713107958161366450033694649760693768166809191972502902370019829563473877650751 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G012082E2AtanDown * q11EdgeS003G012082E2AtanH0) + (((-q11EdgeS003G012082E2AtanDown) * q11EdgeS003G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G012082E2AtanUp - q11EdgeS003G012082E2AtanDown)) = q11EdgeS003G012082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1810a088a4fec174 : q11EdgeS003G012082E2AtanShifted.lo = N3.frac (119304059897408446314301530877165198789986041270938808540244159406406665119610471152559356720196928768907948990481870101935812544546531748316794215037673066245091497145103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6f383357e0c5dda : q11EdgeS003G012082E2AtanShifted.hi = N3.frac (119304059897590337872843539297045872708664049160819494749202595255868209770301750238050287235634989167563361477799338975054555002079448876150402256305868469173032284261617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanShifted_exact : atanS q11EdgeS003G012082E2AtanReduced = q11EdgeS003G012082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082E2AtanReduced q11EdgeS003G012082E2AtanRatio q11EdgeS003G012082E2AtanIndex q11EdgeS003G012082E2AtanSeries q11EdgeS003G012082E2AtanShifted
    q11EdgeS003G012082E2AtanIndex_exact q11EdgeS003G012082E2AtanRatio_exact q11EdgeS003G012082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G012082E2AtanSeries.lo = N3.frac (-98469887245596934090820596322213156912547869921226141652499728126085034564905723909378433772681139193614320584834521980948413369083251038290752385452487361) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c564cf118d84f10a
  have hBridge9 : q11EdgeS003G012082E2AtanSeries.hi = N3.frac (-98469887243689662864020211072407765890636011757206470550927789393612177155207713107958161366450033694649760693768166809191972502902370019829563473877650751) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a428465bcb80d50
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-98469887245596934090820596322213156912547869921226141652499728126085034564905723909378433772681139193614320584834521980948413369083251038290752385452487361 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (119304059897408446314301530877165198789986041270938808540244159406406665119610471152559356720196928768907948990481870101935812544546531748316794215037673066245091497145103 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G012082E2AtanSeries.lo) = N3.frac (119304059897408446314301530877165198789986041270938808540244159406406665119610471152559356720196928768907948990481870101935812544546531748316794215037673066245091497145103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-98469887243689662864020211072407765890636011757206470550927789393612177155207713107958161366450033694649760693768166809191972502902370019829563473877650751 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (119304059897590337872843539297045872708664049160819494749202595255868209770301750238050287235634989167563361477799338975054555002079448876150402256305868469173032284261617 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G012082E2AtanSeries.hi) = N3.frac (119304059897590337872843539297045872708664049160819494749202595255868209770301750238050287235634989167563361477799338975054555002079448876150402256305868469173032284261617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G012082E2AtanShifted.lo = N3.frac (119304059897408446314301530877165198789986041270938808540244159406406665119610471152559356720196928768907948990481870101935812544546531748316794215037673066245091497145103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1810a088a4fec174
  have hBridge21 : q11EdgeS003G012082E2AtanShifted.hi = N3.frac (119304059897590337872843539297045872708664049160819494749202595255868209770301750238050287235634989167563361477799338975054555002079448876150402256305868469173032284261617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6f383357e0c5dda
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (119304059897408446314301530877165198789986041270938808540244159406406665119610471152559356720196928768907948990481870101935812544546531748316794215037673066245091497145103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (119304059897408446314301530877165198789986041270938808540244159406406665119610471152559356720196928768907948990481870101935812544546531748316794215037673066245091497145103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G012082E2AtanSeries.lo) = q11EdgeS003G012082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (119304059897590337872843539297045872708664049160819494749202595255868209770301750238050287235634989167563361477799338975054555002079448876150402256305868469173032284261617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (119304059897590337872843539297045872708664049160819494749202595255868209770301750238050287235634989167563361477799338975054555002079448876150402256305868469173032284261617 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G012082E2AtanSeries.hi) = q11EdgeS003G012082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G012082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6db329e3de56ab25 : q11EdgeS003G012082E2AtanPositive.lo = N3.frac (194842166481268398699055449253645838132935245733005463989509730138454397030163495701194042567152111411411747381763555643139743167676032018585705762067272591800884270265103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d34648f32101dfb3 : q11EdgeS003G012082E2AtanPositive.hi = N3.frac (194842166481450290258597416169163730683169406847533497229525556944974385239897979943992172157968919133504096320014322264460401387785758115865183698905057618278135926557937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E2AtanPositive_exact : atanP q11EdgeS003G012082E2AtanMagnitude = q11EdgeS003G012082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082E2AtanMagnitude q11EdgeS003G012082E2AtanReduced q11EdgeS003G012082E2AtanShifted q11EdgeS003G012082E2AtanPositive
    q11EdgeS003G012082E2AtanReduced_exact q11EdgeS003G012082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E2AtanMagnitude = N3.frac (1896051104599651066721) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (1896051104599651066721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608486891249651066720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082E2AtanShifted.lo = N3.frac (119304059897408446314301530877165198789986041270938808540244159406406665119610471152559356720196928768907948990481870101935812544546531748316794215037673066245091497145103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1810a088a4fec174
  have hBridge24 : q11EdgeS003G012082E2AtanShifted.hi = N3.frac (119304059897590337872843539297045872708664049160819494749202595255868209770301750238050287235634989167563361477799338975054555002079448876150402256305868469173032284261617) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6f383357e0c5dda
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (119304059897590337872843539297045872708664049160819494749202595255868209770301750238050287235634989167563361477799338975054555002079448876150402256305868469173032284261617 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (194842166481268398699055449253645838132935245733005463989509730138454397030163495701194042567152111411411747381763555643139743167676032018585705762067272591800884270265103 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082E2AtanShifted.hi) = N3.frac (194842166481268398699055449253645838132935245733005463989509730138454397030163495701194042567152111411411747381763555643139743167676032018585705762067272591800884270265103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (119304059897408446314301530877165198789986041270938808540244159406406665119610471152559356720196928768907948990481870101935812544546531748316794215037673066245091497145103 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (194842166481450290258597416169163730683169406847533497229525556944974385239897979943992172157968919133504096320014322264460401387785758115865183698905057618278135926557937 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082E2AtanShifted.lo) = N3.frac (194842166481450290258597416169163730683169406847533497229525556944974385239897979943992172157968919133504096320014322264460401387785758115865183698905057618278135926557937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082E2AtanPositive.lo = N3.frac (194842166481268398699055449253645838132935245733005463989509730138454397030163495701194042567152111411411747381763555643139743167676032018585705762067272591800884270265103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6db329e3de56ab25
  have hBridge46 : q11EdgeS003G012082E2AtanPositive.hi = N3.frac (194842166481450290258597416169163730683169406847533497229525556944974385239897979943992172157968919133504096320014322264460401387785758115865183698905057618278135926557937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d34648f32101dfb3
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (194842166481268398699055449253645838132935245733005463989509730138454397030163495701194042567152111411411747381763555643139743167676032018585705762067272591800884270265103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (194842166481268398699055449253645838132935245733005463989509730138454397030163495701194042567152111411411747381763555643139743167676032018585705762067272591800884270265103 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082E2AtanShifted.hi) = q11EdgeS003G012082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (194842166481450290258597416169163730683169406847533497229525556944974385239897979943992172157968919133504096320014322264460401387785758115865183698905057618278135926557937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (194842166481450290258597416169163730683169406847533497229525556944974385239897979943992172157968919133504096320014322264460401387785758115865183698905057618278135926557937 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082E2AtanShifted.lo) = q11EdgeS003G012082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082E2AtanValue_exact : atanI q11EdgeS003G012082E2AtanArgument = q11EdgeS003G012082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082E2AtanArgument q11EdgeS003G012082E2AtanMagnitude q11EdgeS003G012082E2AtanPositive q11EdgeS003G012082E2AtanValue
    q11EdgeS003G012082E2AtanMagnitude_exact q11EdgeS003G012082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E2AtanArgument = N3.frac (1896051104599651066721) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (1896051104599651066721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1896051104599651066721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082E2AtanPositive.lo = N3.frac (194842166481268398699055449253645838132935245733005463989509730138454397030163495701194042567152111411411747381763555643139743167676032018585705762067272591800884270265103) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6db329e3de56ab25
  have hBridge10 : q11EdgeS003G012082E2AtanPositive.hi = N3.frac (194842166481450290258597416169163730683169406847533497229525556944974385239897979943992172157968919133504096320014322264460401387785758115865183698905057618278135926557937) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d34648f32101dfb3
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1071200597634 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (194842166481268398699055449253645838132935245733005463989509730138454397030163495701194042567152111411411747381763555643139743167676032018585705762067272591800884270265103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64967311453220628096220075896894281941001777220128425853953596114375776249396019877758817684912430690829182928633988299333755346487761711174778062324655275377314578300928 rfl
  have hInt13 : (194842166481268398699055449253645838132935245733005463989509730138454397030163495701194042567152111411411747381763555643139743167676032018585705762067272591800884270265103 : Int) * 1099511627776 < ((1071200597634 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 135024387674223098215010569032575124270476414191560285954687435347064038826353444809628472501747118949553969586727805589840223767430162998687395772939344724622685421699071 rfl
  have hBridge14 : (rdn q11EdgeS003G012082E2AtanPositive.lo) = N3.frac (1071200597634) 1099511627776 := root129_rdn_cert (1071200597634 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1071200597636 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (194842166481450290258597416169163730683169406847533497229525556944974385239897979943992172157968919133504096320014322264460401387785758115865183698905057618278135926557937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64967497036480170050805342928451212726083775522076746084600611018426819732440826557552607436018098741931748301436900858759614781836348533303732751422882920703299642458111 rfl
  have hInt17 : (194842166481450290258597416169163730683169406847533497229525556944974385239897979943992172157968919133504096320014322264460401387785758115865183698905057618278135926557937 : Int) * 1099511627776 ≤ (1071200597636 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 135024202090963556260425302001018193485394415889611965724040420443012995343308638129834682750641450898451404213924893030414364332081576176558441083841117079296700357541888 rfl
  have hBridge18 : (rup q11EdgeS003G012082E2AtanPositive.hi) = N3.frac (1071200597636) 1099511627776 := root129_rup_cert (1071200597636 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082E2AtanValue.lo = N3.frac (535600298817) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G012082E2AtanValue.hi = N3.frac (267800149409) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1071200597634 : Int) * 549755813888 = (535600298817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082E2AtanPositive.lo) = q11EdgeS003G012082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1071200597636 : Int) * 274877906944 = (267800149409 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082E2AtanPositive.hi) = q11EdgeS003G012082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082E2 : EV := ⟨⟨((-465689263103 : Rat) / 1099511627776), ((-465689263101 : Rat) / 1099511627776)⟩, ⟨((-871495169707 : Rat) / 1099511627776), ((-435747584853 : Rat) / 549755813888)⟩, ⟨((535600298817 : Rat) / 549755813888), ((267800149409 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G012082E2AtU_exact : edge q11EdgeS003G012082E2U q11EdgeS003G012082Y = q11EdgeS003G012082E2 := by
  refine q11Edge082_exact q11EdgeS003G012082E2U q11EdgeS003G012082Y q11EdgeS003G012082E2LogArgument q11EdgeS003G012082E2AtanArgument q11EdgeS003G012082E2LogValue q11EdgeS003G012082E2AtanValue q11EdgeS003G012082E2
    q11EdgeS003G012082E2LogArgument_exact q11EdgeS003G012082E2AtanArgument_exact q11EdgeS003G012082E2LogValue_exact q11EdgeS003G012082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E2U = N3.frac (1896051104599651066721) (5063226162868732645000) := rfl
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
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (1896051104599651066721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1896051104599651066721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082E2LogValue.lo = N3.frac (-871495169707) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G012082E2LogValue.hi = N3.frac (-435747584853) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-871495169707 : Int) * (1099511627776 : Int) = (-871495169707 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.lo) = N3.frac (-871495169707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-435747584853 : Int) * (549755813888 : Int) = (-435747584853 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.hi) = N3.frac (-435747584853) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082E2AtanValue.lo = N3.frac (535600298817) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G012082E2AtanValue.hi = N3.frac (267800149409) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-871495169707 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1971006797483 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1971006797483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1896051104599651066721 : Int) * (-1971006797483 : Int) * (5567076040133830720318099947520000 : Int) = (-3737129615541062899857022967863243 : Int) * 5063226162868732645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.lo) - (1 : Rat))) = N3.frac (-3737129615541062899857022967863243) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (535600298817 : Int) * (4349278156354555250248515584 : Int) = (1077530902213024282198359375 : Int) * 1012645232573746529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082E2AtanValue.lo) = N3.frac (1077530902213024282198359375) (4349278156354555250248515584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3737129615541062899857022967863243 : Int) * 4349278156354555250248515584 + (1077530902213024282198359375 : Int) * 5567076040133830720318099947520000) * (5567076040133830720318099947520000 : Int) = (-2357890060708391818643122967863243 : Int) * 5567076040133830720318099947520000 * 4349278156354555250248515584 := rfl
  have hBridge57 : ((q11EdgeS003G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E2AtanValue.lo)) = N3.frac (-2357890060708391818643122967863243) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-435747584853 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-985503398741 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.hi) - (1 : Rat)) = N3.frac (-985503398741) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (75230757299105820544839188480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1896051104599651066721 : Int) * (-985503398741 : Int) * (75230757299105820544839188480000 : Int) = (-50501751561340092550708423199953 : Int) * 5063226162868732645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.hi) - (1 : Rat))) = N3.frac (-50501751561340092550708423199953) (75230757299105820544839188480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2174639078177277625124257792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (267800149409 : Int) * (2174639078177277625124257792 : Int) = (538765451107518050640859375 : Int) * 1012645232573746529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082E2AtanValue.hi) = N3.frac (538765451107518050640859375) (2174639078177277625124257792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (75230757299105820544839188480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2174639078177277625124257792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2783538020066915360159049973760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-50501751561340092550708423199953 : Int) * 2174639078177277625124257792 + (538765451107518050640859375 : Int) * 75230757299105820544839188480000) * (2783538020066915360159049973760000 : Int) = (-1178945030351960319555911658398261 : Int) * 75230757299105820544839188480000 * 2174639078177277625124257792 := rfl
  have hBridge77 : ((q11EdgeS003G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E2AtanValue.hi)) = N3.frac (-1178945030351960319555911658398261) (2783538020066915360159049973760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5567076040133830720318099947520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-465689263103 : Int) * 5567076040133830720318099947520000 ≤ (-2357890060708391818643122967863243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1955533465978536290245324866322432 rfl
  have hInt80 : (-2357890060708391818643122967863243 : Int) * 1099511627776 < ((-465689263103 : Int)+1) * 5567076040133830720318099947520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3611542574155294430072775081197567 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E2AtanValue.lo))) = N3.frac (-465689263103) 1099511627776 := root129_rdn_cert (-465689263103 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2783538020066915360159049973760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-465689263101 : Int)-1) * 2783538020066915360159049973760000 < (-1178945030351960319555911658398261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652285655191358827559223205822463 rfl
  have hInt84 : (-1178945030351960319555911658398261 : Int) * 1099511627776 ≤ (-465689263101 : Int) * 2783538020066915360159049973760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2131252364875556532599826767937536 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E2AtanValue.hi))) = N3.frac (-465689263101) 1099511627776 := root129_rup_cert (-465689263101 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082E2.g.lo = N3.frac (-465689263103) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-465689263103 : Int) * 1099511627776 = (-465689263103 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E2AtanValue.lo))) = q11EdgeS003G012082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082E2.g.hi = N3.frac (-465689263101) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-465689263101 : Int) * 1099511627776 = (-465689263101 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E2AtanValue.hi))) = q11EdgeS003G012082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082E2.l.lo = N3.frac (-871495169707) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-871495169707 : Int) * 1099511627776 = (-871495169707 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.lo) = q11EdgeS003G012082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082E2.l.hi = N3.frac (-435747584853) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-435747584853 : Int) * 549755813888 = (-435747584853 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E2LogValue.hi) = q11EdgeS003G012082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082E2.a.lo = N3.frac (535600298817) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (535600298817 : Int) * 549755813888 = (535600298817 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G012082E2AtanValue.lo = q11EdgeS003G012082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082E2.a.hi = N3.frac (267800149409) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (267800149409 : Int) * 274877906944 = (267800149409 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G012082E2AtanValue.hi = q11EdgeS003G012082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082E2_exact : edge (q11EdgeS003G012082X - 2) q11EdgeS003G012082Y = q11EdgeS003G012082E2 := by
  rw [q11EdgeS003G012082E2U_exact]
  exact q11EdgeS003G012082E2AtU_exact

end Li2Lean.P0.Q11Data
end
