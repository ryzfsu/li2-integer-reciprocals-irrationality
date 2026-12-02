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
def q11EdgeS003G012082P02U : Rat := ((9490890348902750034221 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082P02LogArgument : Rat := ((91734821218394968595926974822102016671076841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082P02AtanArgument : Rat := ((9490890348902750034221 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082P02U_exact : q11EdgeS003G012082X - pinnedEdge 2 = q11EdgeS003G012082P02U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 32 - (16 : Int) * 5063226162868732645000) * (5063226162868732645000 : Int) = (9490890348902750034221 : Int) * 5063226162868732645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G012082X - pinnedEdge 2) = N3.frac (9490890348902750034221) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082P02U = N3.frac (9490890348902750034221) (5063226162868732645000) := rfl
  have hInt9 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9490890348902750034221 : Int) * 5063226162868732645000 = (9490890348902750034221 : Int) * 5063226162868732645000 := rfl
  have hBridge12 : (q11EdgeS003G012082X - pinnedEdge 2) = q11EdgeS003G012082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082P02LogArgument_exact : q11EdgeS003G012082P02U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082P02LogArgument := by
  have hBridge1 : q11EdgeS003G012082P02U = N3.frac (9490890348902750034221) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9490890348902750034221 : Int) * (9490890348902750034221 : Int) * (25636259176358429956649613388488696025000000 : Int) = (90076999614895364277704474822102016671076841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082P02U * q11EdgeS003G012082P02U) = N3.frac (90076999614895364277704474822102016671076841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02U ^ 2) = (q11EdgeS003G012082P02U * q11EdgeS003G012082P02U) := pow_two q11EdgeS003G012082P02U
  have hBridge8 : (q11EdgeS003G012082P02U ^ 2) = N3.frac (90076999614895364277704474822102016671076841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90076999614895364277704474822102016671076841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (91734821218394968595926974822102016671076841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082P02U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (91734821218394968595926974822102016671076841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082P02LogArgument = N3.frac (91734821218394968595926974822102016671076841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91734821218394968595926974822102016671076841 : Int) * 25636259176358429956649613388488696025000000 = (91734821218394968595926974822102016671076841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082P02U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082P02AtanArgument_exact : q11EdgeS003G012082P02U / q11EdgeS003G012082Y = q11EdgeS003G012082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G012082P02U = N3.frac (9490890348902750034221) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9490890348902750034221 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (9490890348902750034221 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082P02U / q11EdgeS003G012082Y) = N3.frac (9490890348902750034221) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082P02AtanArgument = N3.frac (9490890348902750034221) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9490890348902750034221 : Int) * 1287564213350000000000 = (9490890348902750034221 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082P02U / q11EdgeS003G012082Y) = q11EdgeS003G012082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082P02LogK : Int := 2
def q11EdgeS003G012082P02LogDown : Rat := ((983601994227 : Rat) / 1099511627776)
def q11EdgeS003G012082P02LogUp : Rat := ((245900498557 : Rat) / 274877906944)
def q11EdgeS003G012082P02LogY : Rat := ((-115909633549 : Rat) / 2083113622003)
theorem q11EdgeS003G012082P02LogK_exact : logRed q11EdgeS003G012082P02LogArgument = q11EdgeS003G012082P02LogK := by
  have hBridge1 : q11EdgeS003G012082P02LogArgument = N3.frac (91734821218394968595926974822102016671076841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11841793057373963594465822049825262319764761 : Int) * 91734821218394968595926974822102016671076841 + (-42373762940624878213300306326953148979728467 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082P02LogArgument.num = (91734821218394968595926974822102016671076841 : Int) ∧ q11EdgeS003G012082P02LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (11841793057373963594465822049825262319764761) (-42373762940624878213300306326953148979728467) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91734821218394968595926974822102016671076841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91734821218394968595926974822102016671076841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91734821218394968595926974822102016671076841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102545036705433719826598453553954784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91734821218394968595926974822102016671076841 : Int) * 1 * (102545036705433719826598453553954784100000000 : Int) = (91734821218394968595926974822102016671076841 : Int) * 25636259176358429956649613388488696025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082P02LogArgument / pow2z (2 : Int)) = N3.frac (91734821218394968595926974822102016671076841) (102545036705433719826598453553954784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (102545036705433719826598453553954784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102545036705433719826598453553954784099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91734821218394968595926974822102016671076841 : Int) * 3 ≤ (4 : Int) * 102545036705433719826598453553954784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134975683166549973518612889749513086386769477 rfl
  have hBridge42 : (q11EdgeS003G012082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (102545036705433719826598453553954784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102545036705433719826598453553954784099999999 rfl
  have hInt45 : (2 : Int) * 102545036705433719826598453553954784100000000 ≤ (91734821218394968595926974822102016671076841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70114390244317466134584017358396481813230523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G012082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G012082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91734821218394968595926974822102016671076841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G012082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G012082P02LogDown_exact : rdn (q11EdgeS003G012082P02LogArgument / pow2z q11EdgeS003G012082P02LogK) = q11EdgeS003G012082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P02LogArgument = N3.frac (91734821218394968595926974822102016671076841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102545036705433719826598453553954784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91734821218394968595926974822102016671076841 : Int) * 1 * (102545036705433719826598453553954784100000000 : Int) = (91734821218394968595926974822102016671076841 : Int) * 25636259176358429956649613388488696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P02LogArgument / pow2z q11EdgeS003G012082P02LogK) = N3.frac (91734821218394968595926974822102016671076841) (102545036705433719826598453553954784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102545036705433719826598453553954784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (983601994227 : Int) * 102545036705433719826598453553954784100000000 ≤ (91734821218394968595926974822102016671076841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32274726583041736652595188600754835985935616 rfl
  have hInt18 : (91734821218394968595926974822102016671076841 : Int) * 1099511627776 < ((983601994227 : Int)+1) * 102545036705433719826598453553954784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70270310122391983174003264953199948114064383 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082P02LogArgument / pow2z q11EdgeS003G012082P02LogK)) = N3.frac (983601994227) 1099511627776 := root129_rdn_cert (983601994227 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P02LogDown = N3.frac (983601994227) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (983601994227 : Int) * 1099511627776 = (983601994227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082P02LogArgument / pow2z q11EdgeS003G012082P02LogK)) = q11EdgeS003G012082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P02LogUp_exact : rup (q11EdgeS003G012082P02LogArgument / pow2z q11EdgeS003G012082P02LogK) = q11EdgeS003G012082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P02LogArgument = N3.frac (91734821218394968595926974822102016671076841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102545036705433719826598453553954784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91734821218394968595926974822102016671076841 : Int) * 1 * (102545036705433719826598453553954784100000000 : Int) = (91734821218394968595926974822102016671076841 : Int) * 25636259176358429956649613388488696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P02LogArgument / pow2z q11EdgeS003G012082P02LogK) = N3.frac (91734821218394968595926974822102016671076841) (102545036705433719826598453553954784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102545036705433719826598453553954784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((983601994228 : Int)-1) * 102545036705433719826598453553954784100000000 < (91734821218394968595926974822102016671076841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32274726583041736652595188600754835985935615 rfl
  have hInt18 : (91734821218394968595926974822102016671076841 : Int) * 1099511627776 ≤ (983601994228 : Int) * 102545036705433719826598453553954784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70270310122391983174003264953199948114064384 rfl
  have hBridge19 : (rup (q11EdgeS003G012082P02LogArgument / pow2z q11EdgeS003G012082P02LogK)) = N3.frac (983601994228) 1099511627776 := root129_rup_cert (983601994228 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P02LogUp = N3.frac (245900498557) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (983601994228 : Int) * 274877906944 = (245900498557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082P02LogArgument / pow2z q11EdgeS003G012082P02LogK)) = q11EdgeS003G012082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P02LogY_exact : logCoordinate q11EdgeS003G012082P02LogDown = q11EdgeS003G012082P02LogY := by
  have hBridge1 : q11EdgeS003G012082P02LogDown = N3.frac (983601994227) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((983601994227 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-115909633549 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082P02LogDown - (1 : Rat)) = N3.frac (-115909633549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((983601994227 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2083113622003 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082P02LogDown + (1 : Rat)) = N3.frac (2083113622003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115909633549 : Int) * 1099511627776 * (2083113622003 : Int) = (-115909633549 : Int) * 1099511627776 * (2083113622003 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082P02LogDown - (1 : Rat)) / (q11EdgeS003G012082P02LogDown + (1 : Rat))) = N3.frac (-115909633549) (2083113622003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082P02LogDown = ((q11EdgeS003G012082P02LogDown - (1 : Rat)) / (q11EdgeS003G012082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082P02LogDown = N3.frac (-115909633549) (2083113622003) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt23 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115909633549 : Int) * 2083113622003 = (-115909633549 : Int) * 2083113622003 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082P02LogDown = q11EdgeS003G012082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082P02LogH0 : Rat := ((5336808689767688622868372159153259993913698634312278520516518119064450373257291568367837572750831795296950113846123448465662412 : Rat) / 5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785)
def q11EdgeS003G012082P02LogH1 : Rat := ((410292388383963271746687320553864830995868425365497881269306223808416599998206838125307199259643381827 : Rat) / 1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865)
def q11EdgeS003G012082P02LogH2 : Rat := ((56750890321909514175163021258658933355814050686427376657031733032682135295072 : Rat) / 283126807726540407486730102088863159576917212195796631582831462472992837865985)
def q11EdgeS003G012082P02LogH3 : Rat := ((1868676939924018305064338188381182398718419155169375 : Rat) / 13049235537207607745495110236351036388965880973024133)
def q11EdgeS003G012082P02LogH4 : Rat := ((47853901372264204420070708 : Rat) / 429596873855271299007468891)
def q11EdgeS003G012082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P02LogP1 : Rat := ((13435043149463466335401 : Rat) / 4339362362174457565732009)
def q11EdgeS003G012082P02LogP2 : Rat := ((180500384427945216629657483479548032225830801 : Rat) / 18830065710256288233037677108731654240932007176081)
def q11EdgeS003G012082P02LogP3 : Rat := ((2425030453284187518536892138926216910014161148635698803592142486201 : Rat) / 81710478420357981958652266115112022965921273360980268855074015143720876729)
def q11EdgeS003G012082P02LogP4 : Rat := ((32580388778636008048369831549268623870225443567368716954601366694734222420066814680301601 : Rat) / 354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561)
def q11EdgeS003G012082P02LogP5 : Rat := ((437718929067270090888134258823726988868433414172146820803715343349242101607355540601530270014231921396903277001 : Rat) / 1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049)
def q11EdgeS003G012082P02LogP6 : Rat := ((5880772699355711982709693427436921866814361599795933805655230242613248391249893658308485357259911209476841986213472158770301475412401 : Rat) / 6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441)
theorem q11EdgeS003G012082P02LogH6_exact : hsum (q11EdgeS003G012082P02LogY ^ 2) 6 0 = q11EdgeS003G012082P02LogH6 := by
  have hBridge1 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt2 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge6 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge8 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082P02LogH5_exact : hsum (q11EdgeS003G012082P02LogY ^ 2) 5 1 = q11EdgeS003G012082P02LogH5 := by
  have hBridge1 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt2 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge6 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge8 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13435043149463466335401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4339362362174457565732009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH6)) = q11EdgeS003G012082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 5 0 q11EdgeS003G012082P02LogH6 q11EdgeS003G012082P02LogH5 q11EdgeS003G012082P02LogH6_exact hBridge32
theorem q11EdgeS003G012082P02LogH4_exact : hsum (q11EdgeS003G012082P02LogY ^ 2) 4 2 = q11EdgeS003G012082P02LogH4 := by
  have hBridge1 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt2 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge6 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge8 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P02LogH4 = N3.frac (47853901372264204420070708) (429596873855271299007468891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47732985983919033223052099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13435043149463466335401 : Int) * (1 : Int) * (47732985983919033223052099 : Int) = (13435043149463466335401 : Int) * 4339362362174457565732009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH5) = N3.frac (13435043149463466335401) (47732985983919033223052099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47732985983919033223052099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429596873855271299007468891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47732985983919033223052099 + (13435043149463466335401 : Int) * 9) * (429596873855271299007468891 : Int) = (47853901372264204420070708 : Int) * 9 * 47732985983919033223052099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH5)) = N3.frac (47853901372264204420070708) (429596873855271299007468891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429596873855271299007468891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429596873855271299007468891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47853901372264204420070708 : Int) * 429596873855271299007468891 = (47853901372264204420070708 : Int) * 429596873855271299007468891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH5)) = q11EdgeS003G012082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 4 1 q11EdgeS003G012082P02LogH5 q11EdgeS003G012082P02LogH4 q11EdgeS003G012082P02LogH5_exact hBridge32
theorem q11EdgeS003G012082P02LogH3_exact : hsum (q11EdgeS003G012082P02LogY ^ 2) 3 3 = q11EdgeS003G012082P02LogH3 := by
  have hBridge1 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt2 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge6 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge8 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P02LogH3 = N3.frac (1868676939924018305064338188381182398718419155169375) (13049235537207607745495110236351036388965880973024133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P02LogH4 = N3.frac (47853901372264204420070708) (429596873855271299007468891) := rfl
  have hInt19 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429596873855271299007468891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1864176505315372535070730033764433769852268710432019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13435043149463466335401 : Int) * (47853901372264204420070708 : Int) * (1864176505315372535070730033764433769852268710432019 : Int) = (642919229806538570515450659535518409450063533908 : Int) * 4339362362174457565732009 * 429596873855271299007468891 := rfl
  have hBridge23 : ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH4) = N3.frac (642919229806538570515450659535518409450063533908) (1864176505315372535070730033764433769852268710432019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1864176505315372535070730033764433769852268710432019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13049235537207607745495110236351036388965880973024133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1864176505315372535070730033764433769852268710432019 + (642919229806538570515450659535518409450063533908 : Int) * 7) * (13049235537207607745495110236351036388965880973024133 : Int) = (1868676939924018305064338188381182398718419155169375 : Int) * 7 * 1864176505315372535070730033764433769852268710432019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH4)) = N3.frac (1868676939924018305064338188381182398718419155169375) (13049235537207607745495110236351036388965880973024133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13049235537207607745495110236351036388965880973024133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13049235537207607745495110236351036388965880973024133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1868676939924018305064338188381182398718419155169375 : Int) * 13049235537207607745495110236351036388965880973024133 = (1868676939924018305064338188381182398718419155169375 : Int) * 13049235537207607745495110236351036388965880973024133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH4)) = q11EdgeS003G012082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 3 2 q11EdgeS003G012082P02LogH4 q11EdgeS003G012082P02LogH3 q11EdgeS003G012082P02LogH4_exact hBridge32
theorem q11EdgeS003G012082P02LogH2_exact : hsum (q11EdgeS003G012082P02LogY ^ 2) 2 4 = q11EdgeS003G012082P02LogH2 := by
  have hBridge1 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt2 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge6 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge8 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P02LogH2 = N3.frac (56750890321909514175163021258658933355814050686427376657031733032682135295072) (283126807726540407486730102088863159576917212195796631582831462472992837865985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P02LogH3 = N3.frac (1868676939924018305064338188381182398718419155169375) (13049235537207607745495110236351036388965880973024133) := rfl
  have hInt19 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13049235537207607745495110236351036388965880973024133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56625361545308081497346020417772631915383442439159326316566292494598567573197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13435043149463466335401 : Int) * (1868676939924018305064338188381182398718419155169375 : Int) * (56625361545308081497346020417772631915383442439159326316566292494598567573197 : Int) = (25105755320286535563400168177260288086121649453610068093088107616713544375 : Int) * 4339362362174457565732009 * 13049235537207607745495110236351036388965880973024133 := rfl
  have hBridge23 : ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH3) = N3.frac (25105755320286535563400168177260288086121649453610068093088107616713544375) (56625361545308081497346020417772631915383442439159326316566292494598567573197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56625361545308081497346020417772631915383442439159326316566292494598567573197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (283126807726540407486730102088863159576917212195796631582831462472992837865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56625361545308081497346020417772631915383442439159326316566292494598567573197 + (25105755320286535563400168177260288086121649453610068093088107616713544375 : Int) * 5) * (283126807726540407486730102088863159576917212195796631582831462472992837865985 : Int) = (56750890321909514175163021258658933355814050686427376657031733032682135295072 : Int) * 5 * 56625361545308081497346020417772631915383442439159326316566292494598567573197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH3)) = N3.frac (56750890321909514175163021258658933355814050686427376657031733032682135295072) (283126807726540407486730102088863159576917212195796631582831462472992837865985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (283126807726540407486730102088863159576917212195796631582831462472992837865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (283126807726540407486730102088863159576917212195796631582831462472992837865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56750890321909514175163021258658933355814050686427376657031733032682135295072 : Int) * 283126807726540407486730102088863159576917212195796631582831462472992837865985 = (56750890321909514175163021258658933355814050686427376657031733032682135295072 : Int) * 283126807726540407486730102088863159576917212195796631582831462472992837865985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH3)) = q11EdgeS003G012082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 2 3 q11EdgeS003G012082P02LogH3 q11EdgeS003G012082P02LogH2 q11EdgeS003G012082P02LogH3_exact hBridge32
theorem q11EdgeS003G012082P02LogH1_exact : hsum (q11EdgeS003G012082P02LogY ^ 2) 1 5 = q11EdgeS003G012082P02LogH1 := by
  have hBridge1 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt2 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge6 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge8 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P02LogH1 = N3.frac (410292388383963271746687320553864830995868425365497881269306223808416599998206838125307199259643381827) (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P02LogH2 = N3.frac (56750890321909514175163021258658933355814050686427376657031733032682135295072) (283126807726540407486730102088863159576917212195796631582831462472992837865985) := rfl
  have hInt19 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (283126807726540407486730102088863159576917212195796631582831462472992837865985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13435043149463466335401 : Int) * (56750890321909514175163021258658933355814050686427376657031733032682135295072 : Int) * (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 : Int) = (762450660245322950185181814474766128184195255374775495330920872384489542217573516473014699654443872 : Int) * 4339362362174457565732009 * 283126807726540407486730102088863159576917212195796631582831462472992837865985 := rfl
  have hBridge23 : ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH2) = N3.frac (762450660245322950185181814474766128184195255374775495330920872384489542217573516473014699654443872) (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 + (762450660245322950185181814474766128184195255374775495330920872384489542217573516473014699654443872 : Int) * 3) * (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 : Int) = (410292388383963271746687320553864830995868425365497881269306223808416599998206838125307199259643381827 : Int) * 3 * 1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH2)) = N3.frac (410292388383963271746687320553864830995868425365497881269306223808416599998206838125307199259643381827) (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (410292388383963271746687320553864830995868425365497881269306223808416599998206838125307199259643381827 : Int) * 1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 = (410292388383963271746687320553864830995868425365497881269306223808416599998206838125307199259643381827 : Int) * 1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH2)) = q11EdgeS003G012082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 1 4 q11EdgeS003G012082P02LogH2 q11EdgeS003G012082P02LogH1 q11EdgeS003G012082P02LogH2_exact hBridge32
theorem q11EdgeS003G012082P02LogH0_exact : hsum (q11EdgeS003G012082P02LogY ^ 2) 0 6 = q11EdgeS003G012082P02LogH0 := by
  have hBridge1 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt2 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge6 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge8 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P02LogH0 = N3.frac (5336808689767688622868372159153259993913698634312278520516518119064450373257291568367837572750831795296950113846123448465662412) (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P02LogH1 = N3.frac (410292388383963271746687320553864830995868425365497881269306223808416599998206838125307199259643381827) (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865) := rfl
  have hInt19 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13435043149463466335401 : Int) * (410292388383963271746687320553864830995868425365497881269306223808416599998206838125307199259643381827 : Int) * (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 : Int) = (5512295941834969645235196027525384075961576454361299467196919583214043284273950572341865477370805029676257271708482290157627 : Int) * 4339362362174457565732009 * 1228589813171153846389506416218170194603052690330369317321925908808096331367967793826502553679966813865 := rfl
  have hBridge23 : ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH1) = N3.frac (5512295941834969645235196027525384075961576454361299467196919583214043284273950572341865477370805029676257271708482290157627) (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 + (5512295941834969645235196027525384075961576454361299467196919583214043284273950572341865477370805029676257271708482290157627 : Int) * 1) * (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 : Int) = (5336808689767688622868372159153259993913698634312278520516518119064450373257291568367837572750831795296950113846123448465662412 : Int) * 1 * 5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH1)) = N3.frac (5336808689767688622868372159153259993913698634312278520516518119064450373257291568367837572750831795296950113846123448465662412) (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5336808689767688622868372159153259993913698634312278520516518119064450373257291568367837572750831795296950113846123448465662412 : Int) * 5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 = (5336808689767688622868372159153259993913698634312278520516518119064450373257291568367837572750831795296950113846123448465662412 : Int) * 5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P02LogY ^ 2) * q11EdgeS003G012082P02LogH1)) = q11EdgeS003G012082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 0 5 q11EdgeS003G012082P02LogH1 q11EdgeS003G012082P02LogH0 q11EdgeS003G012082P02LogH1_exact hBridge32
theorem q11EdgeS003G012082P02LogP0_exact : (q11EdgeS003G012082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P02LogP0 := by
  have hBridge1 : q11EdgeS003G012082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082P02LogP1_exact : (q11EdgeS003G012082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P02LogP1 := by
  have hBridge1 : q11EdgeS003G012082P02LogP1 = N3.frac (13435043149463466335401) (4339362362174457565732009) := rfl
  have hBridge2 : q11EdgeS003G012082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt4 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge8 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge10 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13435043149463466335401 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 1 * 4339362362174457565732009 := rfl
  have hBridge15 : (q11EdgeS003G012082P02LogP0 * (q11EdgeS003G012082P02LogY ^ 2)) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13435043149463466335401 : Int) * 4339362362174457565732009 = (13435043149463466335401 : Int) * 4339362362174457565732009 := rfl
  have hBridge19 : (q11EdgeS003G012082P02LogP0 * (q11EdgeS003G012082P02LogY ^ 2)) = q11EdgeS003G012082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 0 q11EdgeS003G012082P02LogP0 q11EdgeS003G012082P02LogP1 q11EdgeS003G012082P02LogP0_exact hBridge19
theorem q11EdgeS003G012082P02LogP2_exact : (q11EdgeS003G012082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P02LogP2 := by
  have hBridge1 : q11EdgeS003G012082P02LogP2 = N3.frac (180500384427945216629657483479548032225830801) (18830065710256288233037677108731654240932007176081) := rfl
  have hBridge2 : q11EdgeS003G012082P02LogP1 = N3.frac (13435043149463466335401) (4339362362174457565732009) := rfl
  have hBridge3 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt4 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge8 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge10 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge9.trans hBridge8
  have hInt11 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18830065710256288233037677108731654240932007176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13435043149463466335401 : Int) * (13435043149463466335401 : Int) * (18830065710256288233037677108731654240932007176081 : Int) = (180500384427945216629657483479548032225830801 : Int) * 4339362362174457565732009 * 4339362362174457565732009 := rfl
  have hBridge15 : (q11EdgeS003G012082P02LogP1 * (q11EdgeS003G012082P02LogY ^ 2)) = N3.frac (180500384427945216629657483479548032225830801) (18830065710256288233037677108731654240932007176081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18830065710256288233037677108731654240932007176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18830065710256288233037677108731654240932007176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180500384427945216629657483479548032225830801 : Int) * 18830065710256288233037677108731654240932007176081 = (180500384427945216629657483479548032225830801 : Int) * 18830065710256288233037677108731654240932007176081 := rfl
  have hBridge19 : (q11EdgeS003G012082P02LogP1 * (q11EdgeS003G012082P02LogY ^ 2)) = q11EdgeS003G012082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 1 q11EdgeS003G012082P02LogP1 q11EdgeS003G012082P02LogP2 q11EdgeS003G012082P02LogP1_exact hBridge19
theorem q11EdgeS003G012082P02LogP3_exact : (q11EdgeS003G012082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P02LogP3 := by
  have hBridge1 : q11EdgeS003G012082P02LogP3 = N3.frac (2425030453284187518536892138926216910014161148635698803592142486201) (81710478420357981958652266115112022965921273360980268855074015143720876729) := rfl
  have hBridge2 : q11EdgeS003G012082P02LogP2 = N3.frac (180500384427945216629657483479548032225830801) (18830065710256288233037677108731654240932007176081) := rfl
  have hBridge3 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt4 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge8 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge10 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge9.trans hBridge8
  have hInt11 : (18830065710256288233037677108731654240932007176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81710478420357981958652266115112022965921273360980268855074015143720876729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (180500384427945216629657483479548032225830801 : Int) * (13435043149463466335401 : Int) * (81710478420357981958652266115112022965921273360980268855074015143720876729 : Int) = (2425030453284187518536892138926216910014161148635698803592142486201 : Int) * 18830065710256288233037677108731654240932007176081 * 4339362362174457565732009 := rfl
  have hBridge15 : (q11EdgeS003G012082P02LogP2 * (q11EdgeS003G012082P02LogY ^ 2)) = N3.frac (2425030453284187518536892138926216910014161148635698803592142486201) (81710478420357981958652266115112022965921273360980268855074015143720876729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81710478420357981958652266115112022965921273360980268855074015143720876729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81710478420357981958652266115112022965921273360980268855074015143720876729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2425030453284187518536892138926216910014161148635698803592142486201 : Int) * 81710478420357981958652266115112022965921273360980268855074015143720876729 = (2425030453284187518536892138926216910014161148635698803592142486201 : Int) * 81710478420357981958652266115112022965921273360980268855074015143720876729 := rfl
  have hBridge19 : (q11EdgeS003G012082P02LogP2 * (q11EdgeS003G012082P02LogY ^ 2)) = q11EdgeS003G012082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 2 q11EdgeS003G012082P02LogP2 q11EdgeS003G012082P02LogP3 q11EdgeS003G012082P02LogP2_exact hBridge19
theorem q11EdgeS003G012082P02LogP4_exact : (q11EdgeS003G012082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P02LogP4 := by
  have hBridge1 : q11EdgeS003G012082P02LogP4 = N3.frac (32580388778636008048369831549268623870225443567368716954601366694734222420066814680301601) (354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561) := rfl
  have hBridge2 : q11EdgeS003G012082P02LogP3 = N3.frac (2425030453284187518536892138926216910014161148635698803592142486201) (81710478420357981958652266115112022965921273360980268855074015143720876729) := rfl
  have hBridge3 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt4 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge8 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge10 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge9.trans hBridge8
  have hInt11 : (81710478420357981958652266115112022965921273360980268855074015143720876729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2425030453284187518536892138926216910014161148635698803592142486201 : Int) * (13435043149463466335401 : Int) * (354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561 : Int) = (32580388778636008048369831549268623870225443567368716954601366694734222420066814680301601 : Int) * 81710478420357981958652266115112022965921273360980268855074015143720876729 * 4339362362174457565732009 := rfl
  have hBridge15 : (q11EdgeS003G012082P02LogP3 * (q11EdgeS003G012082P02LogY ^ 2)) = N3.frac (32580388778636008048369831549268623870225443567368716954601366694734222420066814680301601) (354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32580388778636008048369831549268623870225443567368716954601366694734222420066814680301601 : Int) * 354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561 = (32580388778636008048369831549268623870225443567368716954601366694734222420066814680301601 : Int) * 354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561 := rfl
  have hBridge19 : (q11EdgeS003G012082P02LogP3 * (q11EdgeS003G012082P02LogY ^ 2)) = q11EdgeS003G012082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 3 q11EdgeS003G012082P02LogP3 q11EdgeS003G012082P02LogP4 q11EdgeS003G012082P02LogP3_exact hBridge19
theorem q11EdgeS003G012082P02LogP5_exact : (q11EdgeS003G012082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P02LogP5 := by
  have hBridge1 : q11EdgeS003G012082P02LogP5 = N3.frac (437718929067270090888134258823726988868433414172146820803715343349242101607355540601530270014231921396903277001) (1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049) := rfl
  have hBridge2 : q11EdgeS003G012082P02LogP4 = N3.frac (32580388778636008048369831549268623870225443567368716954601366694734222420066814680301601) (354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561) := rfl
  have hBridge3 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt4 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge8 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge10 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge9.trans hBridge8
  have hInt11 : (354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32580388778636008048369831549268623870225443567368716954601366694734222420066814680301601 : Int) * (13435043149463466335401 : Int) * (1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049 : Int) = (437718929067270090888134258823726988868433414172146820803715343349242101607355540601530270014231921396903277001 : Int) * 354571374652569652637664189384753302915743922173266758245866063148079749312544817843146480138518561 * 4339362362174457565732009 := rfl
  have hBridge15 : (q11EdgeS003G012082P02LogP4 * (q11EdgeS003G012082P02LogY ^ 2)) = N3.frac (437718929067270090888134258823726988868433414172146820803715343349242101607355540601530270014231921396903277001) (1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (437718929067270090888134258823726988868433414172146820803715343349242101607355540601530270014231921396903277001 : Int) * 1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049 = (437718929067270090888134258823726988868433414172146820803715343349242101607355540601530270014231921396903277001 : Int) * 1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049 := rfl
  have hBridge19 : (q11EdgeS003G012082P02LogP4 * (q11EdgeS003G012082P02LogY ^ 2)) = q11EdgeS003G012082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 4 q11EdgeS003G012082P02LogP4 q11EdgeS003G012082P02LogP5 q11EdgeS003G012082P02LogP4_exact hBridge19
theorem q11EdgeS003G012082P02LogP6_exact : (q11EdgeS003G012082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P02LogP6 := by
  have hBridge1 : q11EdgeS003G012082P02LogP6 = N3.frac (5880772699355711982709693427436921866814361599795933805655230242613248391249893658308485357259911209476841986213472158770301475412401) (6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441) := rfl
  have hBridge2 : q11EdgeS003G012082P02LogP5 = N3.frac (437718929067270090888134258823726988868433414172146820803715343349242101607355540601530270014231921396903277001) (1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049) := rfl
  have hBridge3 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hInt4 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge8 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge10 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge9.trans hBridge8
  have hInt11 : (1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437718929067270090888134258823726988868433414172146820803715343349242101607355540601530270014231921396903277001 : Int) * (13435043149463466335401 : Int) * (6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441 : Int) = (5880772699355711982709693427436921866814361599795933805655230242613248391249893658308485357259911209476841986213472158770301475412401 : Int) * 1538613677871819236139433466991553999953170868068662978657812755983040787871000755496535557654678496469631704639080798319049 * 4339362362174457565732009 := rfl
  have hBridge15 : (q11EdgeS003G012082P02LogP5 * (q11EdgeS003G012082P02LogY ^ 2)) = N3.frac (5880772699355711982709693427436921866814361599795933805655230242613248391249893658308485357259911209476841986213472158770301475412401) (6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5880772699355711982709693427436921866814361599795933805655230242613248391249893658308485357259911209476841986213472158770301475412401 : Int) * 6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441 = (5880772699355711982709693427436921866814361599795933805655230242613248391249893658308485357259911209476841986213472158770301475412401 : Int) * 6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441 := rfl
  have hBridge19 : (q11EdgeS003G012082P02LogP5 * (q11EdgeS003G012082P02LogY ^ 2)) = q11EdgeS003G012082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02LogY ^ 2) 5 q11EdgeS003G012082P02LogP5 q11EdgeS003G012082P02LogP6 q11EdgeS003G012082P02LogP5_exact hBridge19
def q11EdgeS003G012082P02LogPositive : QI := ⟨((1401761121863 : Rat) / 1099511627776), ((1401761121865 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P02LogPositive_exact : logPos q11EdgeS003G012082P02LogArgument q11EdgeS003G012082P02LogK = q11EdgeS003G012082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082P02LogArgument q11EdgeS003G012082P02LogK q11EdgeS003G012082P02LogDown q11EdgeS003G012082P02LogUp q11EdgeS003G012082P02LogY q11EdgeS003G012082P02LogH0 q11EdgeS003G012082P02LogP6 q11EdgeS003G012082P02LogPositive
    q11EdgeS003G012082P02LogDown_exact q11EdgeS003G012082P02LogUp_exact q11EdgeS003G012082P02LogY_exact q11EdgeS003G012082P02LogH0_exact q11EdgeS003G012082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P02LogDown = N3.frac (983601994227) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082P02LogUp = N3.frac (245900498557) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G012082P02LogY = N3.frac (-115909633549) (2083113622003) := rfl
  have hBridge7 : q11EdgeS003G012082P02LogH0 = N3.frac (5336808689767688622868372159153259993913698634312278520516518119064450373257291568367837572750831795296950113846123448465662412) (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785) := rfl
  have hBridge8 : q11EdgeS003G012082P02LogP6 = N3.frac (5880772699355711982709693427436921866814361599795933805655230242613248391249893658308485357259911209476841986213472158770301475412401) (6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (983601994227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983601994226 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2083113622003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2083113622002 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115909633549 : Int) * 1 < (0 : Int) * 2083113622003 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115909633548 rfl
  have hBridge16 : q11EdgeS003G012082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G012082P02LogY) = N3.frac (115909633549) (2083113622003) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115909633549) (2083113622003))
  have hInt18 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115909633549 : Int) * (5336808689767688622868372159153259993913698634312278520516518119064450373257291568367837572750831795296950113846123448465662412 : Int) * (11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355 : Int) = (-618587539552091614217409478229608272023258779034357960944293493382179193477348935181763533095102541277807269333237999885871116484463460188 : Int) * 2083113622003 * 5331296393825853653223136963125734609837737057857917221049321199481236329973017617795495707273460990267273856574414966175504785 := rfl
  have hBridge22 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogH0) = N3.frac (-618587539552091614217409478229608272023258779034357960944293493382179193477348935181763533095102541277807269333237999885871116484463460188) (11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-618587539552091614217409478229608272023258779034357960944293493382179193477348935181763533095102541277807269333237999885871116484463460188 : Int) * (11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355 : Int) = (-1237175079104183228434818956459216544046517558068715921888586986764358386954697870363527066190205082555614538666475999771742232968926920376 : Int) * 1 * 11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogH0)) = N3.frac (-1237175079104183228434818956459216544046517558068715921888586986764358386954697870363527066190205082555614538666475999771742232968926920376) (11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13908121165838035785778849400481484344541356834136083163985796899536082740426650359370475940174676784722752768311197535105966532320613773943568256842763006520323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115909633549 : Int) * (5880772699355711982709693427436921866814361599795933805655230242613248391249893658308485357259911209476841986213472158770301475412401 : Int) * (13908121165838035785778849400481484344541356834136083163985796899536082740426650359370475940174676784722752768311197535105966532320613773943568256842763006520323 : Int) = (681638208567284124315868789224347435894997637042724080593758721256523985162288952019755556957228655038738130623780868009979590479305433560241149 : Int) * 2083113622003 * 6676602283683787450614538796448636889645384366588884516874437800582660405177314124517277050287142212145685513487924605662965972627884277752413739441 := rfl
  have hBridge32 : ((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) = N3.frac (681638208567284124315868789224347435894997637042724080593758721256523985162288952019755556957228655038738130623780868009979590479305433560241149) (13908121165838035785778849400481484344541356834136083163985796899536082740426650359370475940174676784722752768311197535105966532320613773943568256842763006520323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2083113622003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115909633549 : Int) * (-115909633549 : Int) * (4339362362174457565732009 : Int) = (13435043149463466335401 : Int) * 2083113622003 * 2083113622003 := rfl
  have hBridge37 : (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) = N3.frac (13435043149463466335401) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G012082P02LogY ^ 2) = (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogY) := pow_two q11EdgeS003G012082P02LogY
  have hBridge39 : (q11EdgeS003G012082P02LogY ^ 2) = N3.frac (13435043149463466335401) (4339362362174457565732009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4339362362174457565732009 - (13435043149463466335401 : Int) * 1) * (4339362362174457565732009 : Int) = (4325927319024994099396608 : Int) * 1 * 4339362362174457565732009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2)) = N3.frac (4325927319024994099396608) (4339362362174457565732009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13908121165838035785778849400481484344541356834136083163985796899536082740426650359370475940174676784722752768311197535105966532320613773943568256842763006520323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4339362362174457565732009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13865060413498061494541134098743746809247755135207585378248597374373307300929682359618757805813472985221315584610018572533512823849540941643591311067009175781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4325927319024994099396608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (681638208567284124315868789224347435894997637042724080593758721256523985162288952019755556957228655038738130623780868009979590479305433560241149 : Int) * 4339362362174457565732009 * (13865060413498061494541134098743746809247755135207585378248597374373307300929682359618757805813472985221315584610018572533512823849540941643591311067009175781376 : Int) = (681638208567284124315868789224347435894997637042724080593758721256523985162288952019755556957228655038738130623780868009979590479305433560241149 : Int) * 13908121165838035785778849400481484344541356834136083163985796899536082740426650359370475940174676784722752768311197535105966532320613773943568256842763006520323 * (4325927319024994099396608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) / ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2))) = N3.frac (681638208567284124315868789224347435894997637042724080593758721256523985162288952019755556957228655038738130623780868009979590479305433560241149) (13865060413498061494541134098743746809247755135207585378248597374373307300929682359618757805813472985221315584610018572533512823849540941643591311067009175781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13865060413498061494541134098743746809247755135207585378248597374373307300929682359618757805813472985221315584610018572533512823849540941643591311067009175781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6932530206749030747270567049371873404623877567603792689124298687186653650464841179809378902906736492610657792305009286266756411924770470821795655533504587890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (681638208567284124315868789224347435894997637042724080593758721256523985162288952019755556957228655038738130623780868009979590479305433560241149 : Int) * (6932530206749030747270567049371873404623877567603792689124298687186653650464841179809378902906736492610657792305009286266756411924770470821795655533504587890688 : Int) = (681638208567284124315868789224347435894997637042724080593758721256523985162288952019755556957228655038738130623780868009979590479305433560241149 : Int) * 1 * 13865060413498061494541134098743746809247755135207585378248597374373307300929682359618757805813472985221315584610018572533512823849540941643591311067009175781376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) / ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2)))) = N3.frac (681638208567284124315868789224347435894997637042724080593758721256523985162288952019755556957228655038738130623780868009979590479305433560241149) (6932530206749030747270567049371873404623877567603792689124298687186653650464841179809378902906736492610657792305009286266756411924770470821795655533504587890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G012082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G012082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G012082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G012082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((245900498557 : Int) * 1099511627776 - (983601994227 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G012082P02LogUp - q11EdgeS003G012082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (983601994227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (983601994227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (983601994227 : Int) = (1 : Int) * 1099511627776 * (983601994227 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G012082P02LogUp - q11EdgeS003G012082P02LogDown) / q11EdgeS003G012082P02LogDown) = N3.frac (1) (983601994227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6932530206749030747270567049371873404623877567603792689124298687186653650464841179809378902906736492610657792305009286266756411924770470821795655533504587890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1237175079104183228434818956459216544046517558068715921888586986764358386954697870363527066190205082555614538666475999771742232968926920376 : Int) * 6932530206749030747270567049371873404623877567603792689124298687186653650464841179809378902906736492610657792305009286266756411924770470821795655533504587890688 - (681638208567284124315868789224347435894997637042724080593758721256523985162288952019755556957228655038738130623780868009979590479305433560241149 : Int) * 11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355) * (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 : Int) = (-891988245518949845953120437757328208017700243406345218939090366109130795141287968558264008285141814699444710762788805915524852116435228036402623405939600288607863 : Int) * 11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355 * 6932530206749030747270567049371873404623877567603792689124298687186653650464841179809378902906736492610657792305009286266756411924770470821795655533504587890688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) / ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2))))) = N3.frac (-891988245518949845953120437757328208017700243406345218939090366109130795141287968558264008285141814699444710762788805915524852116435228036402623405939600288607863) (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G012082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-891988245518949845953120437757328208017700243406345218939090366109130795141287968558264008285141814699444710762788805915524852116435228036402623405939600288607863 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640) * (763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000 : Int) = (973527055372859194980074896946138666333057164035616931904708906415501648483790509031219337053358850528754384903245555886919709133938703536184024463518963080091282025883831001401 : Int) * 8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) / ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2))))) + ((q11EdgeS003G012082P02LogK : Rat) * L2.lo)) = N3.frac (973527055372859194980074896946138666333057164035616931904708906415501648483790509031219337053358850528754384903245555886919709133938703536184024463518963080091282025883831001401) (763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6932530206749030747270567049371873404623877567603792689124298687186653650464841179809378902906736492610657792305009286266756411924770470821795655533504587890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1237175079104183228434818956459216544046517558068715921888586986764358386954697870363527066190205082555614538666475999771742232968926920376 : Int) * 6932530206749030747270567049371873404623877567603792689124298687186653650464841179809378902906736492610657792305009286266756411924770470821795655533504587890688 + (681638208567284124315868789224347435894997637042724080593758721256523985162288952019755556957228655038738130623780868009979590479305433560241149 : Int) * 11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355) * (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 : Int) = (-891988245518948271368858647331001038360797135163768301494548797416504623558641865987858283397662649064108139564595666430443111182630124983548616210388076131553673 : Int) * 11105696140914106329989058374418598875399222478707542714889799876155890695966523601065705770917257555033187974405439894290586505258207784355 * 6932530206749030747270567049371873404623877567603792689124298687186653650464841179809378902906736492610657792305009286266756411924770470821795655533504587890688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) / ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2))))) = N3.frac (-891988245518948271368858647331001038360797135163768301494548797416504623558641865987858283397662649064108139564595666430443111182630124983548616210388076131553673) (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (983601994227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-891988245518948271368858647331001038360797135163768301494548797416504623558641865987858283397662649064108139564595666430443111182630124983548616210388076131553673 : Int) * 983601994227 + (1 : Int) * 8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640) * (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 : Int) = (-891988245510807710007870573648676628375779483079035366754943130889106267469114501595422759476188198797100465687966083489482368886656276892115155394281009174057353 : Int) * 8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 * 983601994227 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) / ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2))))) + ((q11EdgeS003G012082P02LogUp - q11EdgeS003G012082P02LogDown) / q11EdgeS003G012082P02LogDown)) = N3.frac (-891988245510807710007870573648676628375779483079035366754943130889106267469114501595422759476188198797100465687966083489482368886656276892115155394281009174057353) (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G012082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-891988245510807710007870573648676628375779483079035366754943130889106267469114501595422759476188198797100465687966083489482368886656276892115155394281009174057353 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640) * (763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000 : Int) = (973527055373635689574769416836565477615035367829272220577044377797756181181854416361755456394401121096429394663199749357299834440068495043481890838794080086598092973710444961479 : Int) * 8007072388795130513097504942024513782340578590582380555938564983700584966286891562679832632857280648965309750112285725638103655773109893799173982141197799013744640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) / ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2))))) + ((q11EdgeS003G012082P02LogUp - q11EdgeS003G012082P02LogDown) / q11EdgeS003G012082P02LogDown)) + ((q11EdgeS003G012082P02LogK : Rat) * L2.hi)) = N3.frac (973527055373635689574769416836565477615035367829272220577044377797756181181854416361755456394401121096429394663199749357299834440068495043481890838794080086598092973710444961479) (763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1401761121863 : Int) * 763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000 ≤ (973527055372859194980074896946138666333057164035616931904708906415501648483790509031219337053358850528754384903245555886919709133938703536184024463518963080091282025883831001401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361163685565205481904133079962568960646837299564953462295437183150036961833094635608374329350415446077706719180319740028153262563890717172815809637556306914221989429305646514176 rfl
  have hInt115 : (973527055372859194980074896946138666333057164035616931904708906415501648483790509031219337053358850528754384903245555886919709133938703536184024463518963080091282025883831001401 : Int) * 1099511627776 < ((1401761121863 : Int)+1) * 763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402450243114750049511568303821201961283530989484422124780613096820187892282095065727516691696917379484323095550542469829606561785809246759142768676385438749778010570694353485823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) / ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2))))) + ((q11EdgeS003G012082P02LogK : Rat) * L2.lo))) = N3.frac (1401761121863) 1099511627776 := root129_rdn_cert (1401761121863 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1401761121865 : Int)-1) * 763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000 < (973527055373635689574769416836565477615035367829272220577044377797756181181854416361755456394401121096429394663199749357299834440068495043481890838794080086598092973710444961479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451314592657086888678424128219814225231053879666325914266332870782275980390492381704066704590448169439599186264339546992010809130768394811338010976778650125759714089032906440703 rfl
  have hInt119 : (973527055373635689574769416836565477615035367829272220577044377797756181181854416361755456394401121096429394663199749357299834440068495043481890838794080086598092973710444961479 : Int) * 1099511627776 ≤ (1401761121865 : Int) * 763613928679955531415701383783770921930368289049375587076050279970224854115189701335891021047332825562029814730862209857759824349699963931958578313941745664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312299336022868642737277255563956696699314409383049672809717409187948873724697319631824316456884656122430628466522662865749015218931569120620567337163095538240285910967093559296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) / ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2))))) + ((q11EdgeS003G012082P02LogUp - q11EdgeS003G012082P02LogDown) / q11EdgeS003G012082P02LogDown)) + ((q11EdgeS003G012082P02LogK : Rat) * L2.hi))) = N3.frac (1401761121865) 1099511627776 := root129_rup_cert (1401761121865 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G012082P02LogPositive.lo = N3.frac (1401761121863) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G012082P02LogPositive.hi = N3.frac (1401761121865) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1401761121863 : Int) * 1099511627776 = (1401761121863 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) / ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2))))) + ((q11EdgeS003G012082P02LogK : Rat) * L2.lo))) = q11EdgeS003G012082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1401761121865 : Int) * 1099511627776 = (1401761121865 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G012082P02LogY * q11EdgeS003G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P02LogY) * q11EdgeS003G012082P02LogP6) / ((1 : Rat) - (q11EdgeS003G012082P02LogY ^ 2))))) + ((q11EdgeS003G012082P02LogUp - q11EdgeS003G012082P02LogDown) / q11EdgeS003G012082P02LogDown)) + ((q11EdgeS003G012082P02LogK : Rat) * L2.hi))) = q11EdgeS003G012082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G012082P02LogValue : QI := ⟨((1401761121863 : Rat) / 1099511627776), ((1401761121865 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P02LogValue_exact : logI q11EdgeS003G012082P02LogArgument = q11EdgeS003G012082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082P02LogArgument q11EdgeS003G012082P02LogK q11EdgeS003G012082P02LogPositive q11EdgeS003G012082P02LogValue q11EdgeS003G012082P02LogK_exact q11EdgeS003G012082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P02LogArgument = N3.frac (91734821218394968595926974822102016671076841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (91734821218394968595926974822102016671076841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91734821218394968595926974822102016671076840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P02LogPositive.lo = N3.frac (1401761121863) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G012082P02LogPositive.hi = N3.frac (1401761121865) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G012082P02LogValue.lo = N3.frac (1401761121863) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G012082P02LogValue.hi = N3.frac (1401761121865) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1401761121863 : Int) * 1099511627776 = (1401761121863 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G012082P02LogPositive.lo = q11EdgeS003G012082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1401761121865 : Int) * 1099511627776 = (1401761121865 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G012082P02LogPositive.hi = q11EdgeS003G012082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082P02AtanMagnitude : Rat := ((9490890348902750034221 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082P02AtanReduced : Rat := ((1287564213350000000000 : Rat) / 9490890348902750034221)
def q11EdgeS003G012082P02AtanRatio : Rat := ((-4340633495502750034221 : Rat) / 39251125608961000136884)
def q11EdgeS003G012082P02AtanDown : Rat := ((-121590831503 : Rat) / 1099511627776)
def q11EdgeS003G012082P02AtanUp : Rat := ((-60795415751 : Rat) / 549755813888)
def q11EdgeS003G012082P02AtanIndex : Nat := 1
theorem q11EdgeS003G012082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082P02AtanArgument = q11EdgeS003G012082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082P02AtanArgument = N3.frac (9490890348902750034221) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (9490890348902750034221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9490890348902750034221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082P02AtanMagnitude = N3.frac (9490890348902750034221) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9490890348902750034221 : Int) * 1287564213350000000000 = (9490890348902750034221 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082P02AtanArgument = q11EdgeS003G012082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082P02AtanMagnitude = q11EdgeS003G012082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G012082P02AtanMagnitude = N3.frac (9490890348902750034221) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (9490890348902750034221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8203326135552750034220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9490890348902750034221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9490890348902750034221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (9490890348902750034221 : Int) = (1287564213350000000000 : Int) * 1 * (9490890348902750034221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082P02AtanMagnitude) = N3.frac (1287564213350000000000) (9490890348902750034221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082P02AtanReduced = N3.frac (1287564213350000000000) (9490890348902750034221) := rfl
  have hInt14 : (9490890348902750034221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9490890348902750034221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 9490890348902750034221 = (1287564213350000000000 : Int) * 9490890348902750034221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082P02AtanMagnitude) = q11EdgeS003G012082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082P02AtanIndex_exact : atIdx q11EdgeS003G012082P02AtanReduced = q11EdgeS003G012082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G012082P02AtanReduced = N3.frac (1287564213350000000000) (9490890348902750034221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9490890348902750034221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9490890348902750034220 rfl
  have hInt12 : (1 : Int) * 9490890348902750034221 ≤ (1287564213350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 809623357897249965779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G012082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9490890348902750034221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9490890348902750034220 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1287564213350000000000 : Int) * 8 < (3 : Int) * 9490890348902750034221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18172157339908250102662 rfl
  have hBridge25 : q11EdgeS003G012082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G012082P02AtanIndex]
theorem q11EdgeS003G012082P02AtanRatio_exact : (q11EdgeS003G012082P02AtanReduced - (q11EdgeS003G012082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082P02AtanReduced * ((q11EdgeS003G012082P02AtanIndex : Rat) / 4)) = q11EdgeS003G012082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G012082P02AtanReduced = N3.frac (1287564213350000000000) (9490890348902750034221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G012082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G012082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G012082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9490890348902750034221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37963561395611000136884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 4 - (1 : Int) * 9490890348902750034221) * (37963561395611000136884 : Int) = (-4340633495502750034221 : Int) * 9490890348902750034221 * 4 := rfl
  have hBridge16 : (q11EdgeS003G012082P02AtanReduced - ((q11EdgeS003G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4340633495502750034221) (37963561395611000136884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9490890348902750034221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9490890348902750034221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (1 : Int) * (9490890348902750034221 : Int) = (321891053337500000000 : Int) * 9490890348902750034221 * 4 := rfl
  have hBridge22 : (q11EdgeS003G012082P02AtanReduced * ((q11EdgeS003G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (321891053337500000000) (9490890348902750034221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9490890348902750034221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9490890348902750034221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9490890348902750034221 + (321891053337500000000 : Int) * 1) * (9490890348902750034221 : Int) = (9812781402240250034221 : Int) * 1 * 9490890348902750034221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082P02AtanReduced * ((q11EdgeS003G012082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9812781402240250034221) (9490890348902750034221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37963561395611000136884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9490890348902750034221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39251125608961000136884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9812781402240250034221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4340633495502750034221 : Int) * 9490890348902750034221 * (39251125608961000136884 : Int) = (-4340633495502750034221 : Int) * 37963561395611000136884 * (9812781402240250034221 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082P02AtanReduced - ((q11EdgeS003G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P02AtanReduced * ((q11EdgeS003G012082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4340633495502750034221) (39251125608961000136884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082P02AtanRatio = N3.frac (-4340633495502750034221) (39251125608961000136884) := rfl
  have hInt35 : (39251125608961000136884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39251125608961000136884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4340633495502750034221 : Int) * 39251125608961000136884 = (-4340633495502750034221 : Int) * 39251125608961000136884 := rfl
  have hBridge38 : ((q11EdgeS003G012082P02AtanReduced - ((q11EdgeS003G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P02AtanReduced * ((q11EdgeS003G012082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082P02AtanDown_exact : rdn q11EdgeS003G012082P02AtanRatio = q11EdgeS003G012082P02AtanDown := by
  have hBridge1 : q11EdgeS003G012082P02AtanRatio = N3.frac (-4340633495502750034221) (39251125608961000136884) := rfl
  have hInt2 : 0 < (39251125608961000136884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-121590831503 : Int) * 39251125608961000136884 ≤ (-4340633495502750034221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007768931450965334156 rfl
  have hInt4 : (-4340633495502750034221 : Int) * 1099511627776 < ((-121590831503 : Int)+1) * 39251125608961000136884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36243356677510034802727 rfl
  have hBridge5 : (rdn q11EdgeS003G012082P02AtanRatio) = N3.frac (-121590831503) 1099511627776 := root129_rdn_cert (-121590831503 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121590831503 : Int) * 1099511627776 = (-121590831503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082P02AtanRatio) = q11EdgeS003G012082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082P02AtanUp_exact : rup q11EdgeS003G012082P02AtanRatio = q11EdgeS003G012082P02AtanUp := by
  have hBridge1 : q11EdgeS003G012082P02AtanRatio = N3.frac (-4340633495502750034221) (39251125608961000136884) := rfl
  have hInt2 : 0 < (39251125608961000136884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-121590831502 : Int)-1) * 39251125608961000136884 < (-4340633495502750034221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007768931450965334155 rfl
  have hInt4 : (-4340633495502750034221 : Int) * 1099511627776 ≤ (-121590831502 : Int) * 39251125608961000136884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36243356677510034802728 rfl
  have hBridge5 : (rup q11EdgeS003G012082P02AtanRatio) = N3.frac (-121590831502) 1099511627776 := root129_rup_cert (-121590831502 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P02AtanUp = N3.frac (-60795415751) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121590831502 : Int) * 549755813888 = (-60795415751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082P02AtanRatio) = q11EdgeS003G012082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082P02AtanH0 : Rat := ((8911287237976471770572853173610232791982563437345046660419621683323626240398217657753221784278719152968145989981145587095973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G012082P02AtanH1 : Rat := ((2449119361258698335850056384859083899288026347787584784199567147166384861971444934531315289546232763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G012082P02AtanH2 : Rat := ((1213830106539649034472051810082310395017390961929394469361772208386482000613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G012082P02AtanH3 : Rat := ((143326199195707458012201538460164098561768721477759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G012082P02AtanH4 : Rat := ((13165125043010602486616855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G012082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P02AtanP1 : Rat := ((14784330305590937239009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G012082P02AtanP2 : Rat := ((218576422584814615687416780555937579991302081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G012082P02AtanP3 : Rat := ((3231506028508326103189139096063114202438950382139269838981016077729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G012082P02AtanP4 : Rat := ((47775652509975456802529395354972999382937273775448466243720831903223759920283613794930561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G012082P02AtanP5 : Rat := ((706331027272611872997952037673093815452535770325540937722308469159469986673361066996928221035152235438215454049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G012082P02AtanP6 : Rat := ((10442631212285654517549301453300304515556945490550969469090028890004531785623832779860379253821058698700370630359819020566791369797441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G012082P02AtanH6_exact : hsum (-q11EdgeS003G012082P02AtanDown ^ 2) 6 0 = q11EdgeS003G012082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge8 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (-14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082P02AtanH5_exact : hsum (-q11EdgeS003G012082P02AtanDown ^ 2) 5 1 = q11EdgeS003G012082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge8 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (-14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14784330305590937239009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH6)) = q11EdgeS003G012082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P02AtanDown ^ 2) 5 0 q11EdgeS003G012082P02AtanH6 q11EdgeS003G012082P02AtanH5 q11EdgeS003G012082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ad9facac9b61c967 : q11EdgeS003G012082P02AtanH4 = N3.frac (13165125043010602486616855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanH4_exact : hsum (-q11EdgeS003G012082P02AtanDown ^ 2) 4 2 = q11EdgeS003G012082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge8 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (-14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P02AtanH4 = N3.frac (13165125043010602486616855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad9facac9b61c967
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14784330305590937239009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14784330305590937239009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH5) = N3.frac (-14784330305590937239009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14784330305590937239009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13165125043010602486616855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH5)) = N3.frac (13165125043010602486616855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13165125043010602486616855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13165125043010602486616855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH5)) = q11EdgeS003G012082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P02AtanDown ^ 2) 4 1 q11EdgeS003G012082P02AtanH5 q11EdgeS003G012082P02AtanH4 q11EdgeS003G012082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d24d86610be25e9b : q11EdgeS003G012082P02AtanH3 = N3.frac (143326199195707458012201538460164098561768721477759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanH3_exact : hsum (-q11EdgeS003G012082P02AtanDown ^ 2) 3 3 = q11EdgeS003G012082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge8 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (-14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P02AtanH3 = N3.frac (143326199195707458012201538460164098561768721477759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d24d86610be25e9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P02AtanH4 = N3.frac (13165125043010602486616855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad9facac9b61c967
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14784330305590937239009 : Int) * (13165125043010602486616855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-194637557150275841423322854106845769166942896695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH4) = N3.frac (-194637557150275841423322854106845769166942896695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-194637557150275841423322854106845769166942896695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143326199195707458012201538460164098561768721477759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH4)) = N3.frac (143326199195707458012201538460164098561768721477759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143326199195707458012201538460164098561768721477759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143326199195707458012201538460164098561768721477759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH4)) = q11EdgeS003G012082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P02AtanDown ^ 2) 3 2 q11EdgeS003G012082P02AtanH4 q11EdgeS003G012082P02AtanH3 q11EdgeS003G012082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82b9f76dfec3b66d : q11EdgeS003G012082P02AtanH2 = N3.frac (1213830106539649034472051810082310395017390961929394469361772208386482000613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanH2_exact : hsum (-q11EdgeS003G012082P02AtanDown ^ 2) 2 4 = q11EdgeS003G012082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge8 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (-14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P02AtanH2 = N3.frac (1213830106539649034472051810082310395017390961929394469361772208386482000613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82b9f76dfec3b66d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P02AtanH3 = N3.frac (143326199195707458012201538460164098561768721477759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d24d86610be25e9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14784330305590937239009 : Int) * (143326199195707458012201538460164098561768721477759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2118981870354261185834671586506427290211075721081893723300177821860700831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH3) = N3.frac (-2118981870354261185834671586506427290211075721081893723300177821860700831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2118981870354261185834671586506427290211075721081893723300177821860700831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213830106539649034472051810082310395017390961929394469361772208386482000613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH3)) = N3.frac (1213830106539649034472051810082310395017390961929394469361772208386482000613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213830106539649034472051810082310395017390961929394469361772208386482000613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213830106539649034472051810082310395017390961929394469361772208386482000613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH3)) = q11EdgeS003G012082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P02AtanDown ^ 2) 2 3 q11EdgeS003G012082P02AtanH3 q11EdgeS003G012082P02AtanH2 q11EdgeS003G012082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f09dd6fc453b4866 : q11EdgeS003G012082P02AtanH1 = N3.frac (2449119361258698335850056384859083899288026347787584784199567147166384861971444934531315289546232763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanH1_exact : hsum (-q11EdgeS003G012082P02AtanDown ^ 2) 1 5 = q11EdgeS003G012082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge8 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (-14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P02AtanH1 = N3.frac (2449119361258698335850056384859083899288026347787584784199567147166384861971444934531315289546232763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f09dd6fc453b4866
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P02AtanH2 = N3.frac (1213830106539649034472051810082310395017390961929394469361772208386482000613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82b9f76dfec3b66d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14784330305590937239009 : Int) * (1213830106539649034472051810082310395017390961929394469361772208386482000613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17945665229952809316193685766748793078097375534349165089265909868278921305194900745205920865512517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH2) = N3.frac (-17945665229952809316193685766748793078097375534349165089265909868278921305194900745205920865512517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17945665229952809316193685766748793078097375534349165089265909868278921305194900745205920865512517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449119361258698335850056384859083899288026347787584784199567147166384861971444934531315289546232763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH2)) = N3.frac (2449119361258698335850056384859083899288026347787584784199567147166384861971444934531315289546232763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449119361258698335850056384859083899288026347787584784199567147166384861971444934531315289546232763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449119361258698335850056384859083899288026347787584784199567147166384861971444934531315289546232763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH2)) = q11EdgeS003G012082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P02AtanDown ^ 2) 1 4 q11EdgeS003G012082P02AtanH2 q11EdgeS003G012082P02AtanH1 q11EdgeS003G012082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c931d4b994c23a5f : q11EdgeS003G012082P02AtanH0 = N3.frac (8911287237976471770572853173610232791982563437345046660419621683323626240398217657753221784278719152968145989981145587095973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanH0_exact : hsum (-q11EdgeS003G012082P02AtanDown ^ 2) 0 6 = q11EdgeS003G012082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge8 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (-14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P02AtanH0 = N3.frac (8911287237976471770572853173610232791982563437345046660419621683323626240398217657753221784278719152968145989981145587095973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c931d4b994c23a5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P02AtanH1 = N3.frac (2449119361258698335850056384859083899288026347787584784199567147166384861971444934531315289546232763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f09dd6fc453b4866
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14784330305590937239009 : Int) * (2449119361258698335850056384859083899288026347787584784199567147166384861971444934531315289546232763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36208589594666492584906757380203352569867134808212811538612987089717769890137081638499364836958432957258500904424477451867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH1) = N3.frac (-36208589594666492584906757380203352569867134808212811538612987089717769890137081638499364836958432957258500904424477451867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36208589594666492584906757380203352569867134808212811538612987089717769890137081638499364836958432957258500904424477451867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911287237976471770572853173610232791982563437345046660419621683323626240398217657753221784278719152968145989981145587095973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH1)) = N3.frac (8911287237976471770572853173610232791982563437345046660419621683323626240398217657753221784278719152968145989981145587095973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911287237976471770572853173610232791982563437345046660419621683323626240398217657753221784278719152968145989981145587095973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911287237976471770572853173610232791982563437345046660419621683323626240398217657753221784278719152968145989981145587095973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P02AtanDown ^ 2)) * q11EdgeS003G012082P02AtanH1)) = q11EdgeS003G012082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P02AtanDown ^ 2) 0 5 q11EdgeS003G012082P02AtanH1 q11EdgeS003G012082P02AtanH0 q11EdgeS003G012082P02AtanH1_exact hBridge33
theorem q11EdgeS003G012082P02AtanP0_exact : (q11EdgeS003G012082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G012082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a2850110c27f3d3 : q11EdgeS003G012082P02AtanP1 = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanP1_exact : (q11EdgeS003G012082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G012082P02AtanP1 = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a2850110c27f3d3
  have hBridge2 : q11EdgeS003G012082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge10 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14784330305590937239009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P02AtanP0 * (q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14784330305590937239009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14784330305590937239009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P02AtanP0 * (q11EdgeS003G012082P02AtanDown ^ 2)) = q11EdgeS003G012082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02AtanDown ^ 2) 0 q11EdgeS003G012082P02AtanP0 q11EdgeS003G012082P02AtanP1 q11EdgeS003G012082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ce8615dbafc9661b : q11EdgeS003G012082P02AtanP2 = N3.frac (218576422584814615687416780555937579991302081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanP2_exact : (q11EdgeS003G012082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G012082P02AtanP2 = N3.frac (218576422584814615687416780555937579991302081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce8615dbafc9661b
  have hBridge2 : q11EdgeS003G012082P02AtanP1 = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a2850110c27f3d3
  have hBridge3 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge10 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14784330305590937239009 : Int) * (14784330305590937239009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (218576422584814615687416780555937579991302081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P02AtanP1 * (q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (218576422584814615687416780555937579991302081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218576422584814615687416780555937579991302081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (218576422584814615687416780555937579991302081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P02AtanP1 * (q11EdgeS003G012082P02AtanDown ^ 2)) = q11EdgeS003G012082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02AtanDown ^ 2) 1 q11EdgeS003G012082P02AtanP1 q11EdgeS003G012082P02AtanP2 q11EdgeS003G012082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_240b1790a6f5bcbb : q11EdgeS003G012082P02AtanP3 = N3.frac (3231506028508326103189139096063114202438950382139269838981016077729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanP3_exact : (q11EdgeS003G012082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G012082P02AtanP3 = N3.frac (3231506028508326103189139096063114202438950382139269838981016077729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_240b1790a6f5bcbb
  have hBridge2 : q11EdgeS003G012082P02AtanP2 = N3.frac (218576422584814615687416780555937579991302081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce8615dbafc9661b
  have hBridge3 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge10 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218576422584814615687416780555937579991302081 : Int) * (14784330305590937239009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3231506028508326103189139096063114202438950382139269838981016077729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P02AtanP2 * (q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (3231506028508326103189139096063114202438950382139269838981016077729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3231506028508326103189139096063114202438950382139269838981016077729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3231506028508326103189139096063114202438950382139269838981016077729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P02AtanP2 * (q11EdgeS003G012082P02AtanDown ^ 2)) = q11EdgeS003G012082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02AtanDown ^ 2) 2 q11EdgeS003G012082P02AtanP2 q11EdgeS003G012082P02AtanP3 q11EdgeS003G012082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_672240d0acd19fde : q11EdgeS003G012082P02AtanP4 = N3.frac (47775652509975456802529395354972999382937273775448466243720831903223759920283613794930561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanP4_exact : (q11EdgeS003G012082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G012082P02AtanP4 = N3.frac (47775652509975456802529395354972999382937273775448466243720831903223759920283613794930561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_672240d0acd19fde
  have hBridge2 : q11EdgeS003G012082P02AtanP3 = N3.frac (3231506028508326103189139096063114202438950382139269838981016077729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_240b1790a6f5bcbb
  have hBridge3 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge10 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3231506028508326103189139096063114202438950382139269838981016077729 : Int) * (14784330305590937239009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47775652509975456802529395354972999382937273775448466243720831903223759920283613794930561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P02AtanP3 * (q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (47775652509975456802529395354972999382937273775448466243720831903223759920283613794930561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47775652509975456802529395354972999382937273775448466243720831903223759920283613794930561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47775652509975456802529395354972999382937273775448466243720831903223759920283613794930561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P02AtanP3 * (q11EdgeS003G012082P02AtanDown ^ 2)) = q11EdgeS003G012082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02AtanDown ^ 2) 3 q11EdgeS003G012082P02AtanP3 q11EdgeS003G012082P02AtanP4 q11EdgeS003G012082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8ff030c8557ac7e3 : q11EdgeS003G012082P02AtanP5 = N3.frac (706331027272611872997952037673093815452535770325540937722308469159469986673361066996928221035152235438215454049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanP5_exact : (q11EdgeS003G012082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G012082P02AtanP5 = N3.frac (706331027272611872997952037673093815452535770325540937722308469159469986673361066996928221035152235438215454049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ff030c8557ac7e3
  have hBridge2 : q11EdgeS003G012082P02AtanP4 = N3.frac (47775652509975456802529395354972999382937273775448466243720831903223759920283613794930561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_672240d0acd19fde
  have hBridge3 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge10 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47775652509975456802529395354972999382937273775448466243720831903223759920283613794930561 : Int) * (14784330305590937239009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (706331027272611872997952037673093815452535770325540937722308469159469986673361066996928221035152235438215454049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P02AtanP4 * (q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (706331027272611872997952037673093815452535770325540937722308469159469986673361066996928221035152235438215454049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (706331027272611872997952037673093815452535770325540937722308469159469986673361066996928221035152235438215454049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (706331027272611872997952037673093815452535770325540937722308469159469986673361066996928221035152235438215454049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P02AtanP4 * (q11EdgeS003G012082P02AtanDown ^ 2)) = q11EdgeS003G012082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02AtanDown ^ 2) 4 q11EdgeS003G012082P02AtanP4 q11EdgeS003G012082P02AtanP5 q11EdgeS003G012082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ceb49cb530b2b614 : q11EdgeS003G012082P02AtanP6 = N3.frac (10442631212285654517549301453300304515556945490550969469090028890004531785623832779860379253821058698700370630359819020566791369797441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanP6_exact : (q11EdgeS003G012082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G012082P02AtanP6 = N3.frac (10442631212285654517549301453300304515556945490550969469090028890004531785623832779860379253821058698700370630359819020566791369797441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ceb49cb530b2b614
  have hBridge2 : q11EdgeS003G012082P02AtanP5 = N3.frac (706331027272611872997952037673093815452535770325540937722308469159469986673361066996928221035152235438215454049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ff030c8557ac7e3
  have hBridge3 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121590831503 : Int) * (-121590831503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14784330305590937239009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P02AtanDown ^ 2) = (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanDown) := pow_two q11EdgeS003G012082P02AtanDown
  have hBridge10 : (q11EdgeS003G012082P02AtanDown ^ 2) = N3.frac (14784330305590937239009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (706331027272611872997952037673093815452535770325540937722308469159469986673361066996928221035152235438215454049 : Int) * (14784330305590937239009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10442631212285654517549301453300304515556945490550969469090028890004531785623832779860379253821058698700370630359819020566791369797441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P02AtanP5 * (q11EdgeS003G012082P02AtanDown ^ 2)) = N3.frac (10442631212285654517549301453300304515556945490550969469090028890004531785623832779860379253821058698700370630359819020566791369797441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10442631212285654517549301453300304515556945490550969469090028890004531785623832779860379253821058698700370630359819020566791369797441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10442631212285654517549301453300304515556945490550969469090028890004531785623832779860379253821058698700370630359819020566791369797441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P02AtanP5 * (q11EdgeS003G012082P02AtanDown ^ 2)) = q11EdgeS003G012082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P02AtanDown ^ 2) 5 q11EdgeS003G012082P02AtanP5 q11EdgeS003G012082P02AtanP6 q11EdgeS003G012082P02AtanP5_exact hBridge19
def q11EdgeS003G012082P02AtanSeries : QI := ⟨((-17028809079419580644347923416833914656810811673845438706335117387474891410136418329638342609609437602107386908286507969150842127611894524348310171217657579543367 : Rat) / (45045 * 2 ^ 520)), ((-17028809079270162264388525260832635073059118616480198058011467197435509183018444993666608554728028447037472872250786593010408232873585283522290031587765662672057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G012082P02AtanShifted : QI := ⟨((1988213660609698781525770372778091073099829891052250895367448613661164773705998704803457161871954621846231580799271664408533220507682745742017852962287941733962320490278284649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1988213660623948428691891184870096125510246759153357730331776607353022819215732566964211065029909464598476028035267586169987441001470367819607107301443058110061658745623941783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G012082P02AtanPositive : QI := ⟨((21173159317836548501281077442995302331419186054778568827556005719319594334968969085644394882669977886888200797962585508240241774458261727587496664677171886033423260986522070377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21173159317850798148520923195053648239096974987826475264426133033493457307199840377643093959257457012302803695852991606381126840295312321364391014676881706174566191004499448471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G012082P02AtanValue : QI := ⟨((789425358547 : Rat) / 549755813888), ((197356339637 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_5237232a44d124cb : q11EdgeS003G012082P02AtanSeries.lo = N3.frac (-17028809079419580644347923416833914656810811673845438706335117387474891410136418329638342609609437602107386908286507969150842127611894524348310171217657579543367) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4bacc900ac55158 : q11EdgeS003G012082P02AtanSeries.hi = N3.frac (-17028809079270162264388525260832635073059118616480198058011467197435509183018444993666608554728028447037472872250786593010408232873585283522290031587765662672057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanSeries_exact : atser q11EdgeS003G012082P02AtanRatio = q11EdgeS003G012082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082P02AtanRatio q11EdgeS003G012082P02AtanDown q11EdgeS003G012082P02AtanUp q11EdgeS003G012082P02AtanH0 q11EdgeS003G012082P02AtanP6 q11EdgeS003G012082P02AtanSeries
    q11EdgeS003G012082P02AtanDown_exact q11EdgeS003G012082P02AtanUp_exact q11EdgeS003G012082P02AtanH0_exact q11EdgeS003G012082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P02AtanDown = N3.frac (-121590831503) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082P02AtanUp = N3.frac (-60795415751) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082P02AtanH0 = N3.frac (8911287237976471770572853173610232791982563437345046660419621683323626240398217657753221784278719152968145989981145587095973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c931d4b994c23a5f
  have hBridge7 : q11EdgeS003G012082P02AtanP6 = N3.frac (10442631212285654517549301453300304515556945490550969469090028890004531785623832779860379253821058698700370630359819020566791369797441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ceb49cb530b2b614
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-121590831503 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121590831502 rfl
  have hBridge11 : q11EdgeS003G012082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-121590831503 : Int) * (8911287237976471770572853173610232791982563437345046660419621683323626240398217657753221784278719152968145989981145587095973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1083530825027631441734159864018400621606557120224230066158755079372008263215209054845391311527622754917208721394102599227498464132837419 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanH0) = N3.frac (-1083530825027631441734159864018400621606557120224230066158755079372008263215209054845391311527622754917208721394102599227498464132837419) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G012082P02AtanDown) = N3.frac (121590831503) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-121590831503) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (121590831503 : Int) * (10442631212285654517549301453300304515556945490550969469090028890004531785623832779860379253821058698700370630359819020566791369797441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1269728212180993641947407869503590349609674601342938607349423069501943145252195169277051465717033217146749210399730650791311221002395211871583823 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G012082P02AtanDown) * q11EdgeS003G012082P02AtanP6) = N3.frac (1269728212180993641947407869503590349609674601342938607349423069501943145252195169277051465717033217146749210399730650791311221002395211871583823) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1269728212180993641947407869503590349609674601342938607349423069501943145252195169277051465717033217146749210399730650791311221002395211871583823 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1269728212180993641947407869503590349609674601342938607349423069501943145252195169277051465717033217146749210399730650791311221002395211871583823 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G012082P02AtanDown) * q11EdgeS003G012082P02AtanP6) / (13 : Rat)) = N3.frac (1269728212180993641947407869503590349609674601342938607349423069501943145252195169277051465717033217146749210399730650791311221002395211871583823) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1083530825027631441734159864018400621606557120224230066158755079372008263215209054845391311527622754917208721394102599227498464132837419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1269728212180993641947407869503590349609674601342938607349423069501943145252195169277051465717033217146749210399730650791311221002395211871583823 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17028809079419580644347923416833914656810811673845438706335117387474891410136418329638342609609437602107386908286507969150842127611894524348310171217657579543367 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanH0) - (((-q11EdgeS003G012082P02AtanDown) * q11EdgeS003G012082P02AtanP6) / (13 : Rat))) = N3.frac (-17028809079419580644347923416833914656810811673845438706335117387474891410136418329638342609609437602107386908286507969150842127611894524348310171217657579543367) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1083530825027631441734159864018400621606557120224230066158755079372008263215209054845391311527622754917208721394102599227498464132837419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1269728212180993641947407869503590349609674601342938607349423069501943145252195169277051465717033217146749210399730650791311221002395211871583823 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17028809079410781427837509130895219120275151792722643661347810822925959908264769863641744897086347635449967868091680997122771994201910737586763572399387503649977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanH0) + (((-q11EdgeS003G012082P02AtanDown) * q11EdgeS003G012082P02AtanP6) / (13 : Rat))) = N3.frac (-17028809079410781427837509130895219120275151792722643661347810822925959908264769863641744897086347635449967868091680997122771994201910737586763572399387503649977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-60795415751 : Int) * 1099511627776 - (-121590831503 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G012082P02AtanUp - q11EdgeS003G012082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17028809079410781427837509130895219120275151792722643661347810822925959908264769863641744897086347635449967868091680997122771994201910737586763572399387503649977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17028809079270162264388525260832635073059118616480198058011467197435509183018444993666608554728028447037472872250786593010408232873585283522290031587765662672057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanH0) + (((-q11EdgeS003G012082P02AtanDown) * q11EdgeS003G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P02AtanUp - q11EdgeS003G012082P02AtanDown)) = N3.frac (-17028809079270162264388525260832635073059118616480198058011467197435509183018444993666608554728028447037472872250786593010408232873585283522290031587765662672057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G012082P02AtanSeries.lo = N3.frac (-17028809079419580644347923416833914656810811673845438706335117387474891410136418329638342609609437602107386908286507969150842127611894524348310171217657579543367) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5237232a44d124cb
  have hBridge53 : q11EdgeS003G012082P02AtanSeries.hi = N3.frac (-17028809079270162264388525260832635073059118616480198058011467197435509183018444993666608554728028447037472872250786593010408232873585283522290031587765662672057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4bacc900ac55158
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17028809079419580644347923416833914656810811673845438706335117387474891410136418329638342609609437602107386908286507969150842127611894524348310171217657579543367 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17028809079419580644347923416833914656810811673845438706335117387474891410136418329638342609609437602107386908286507969150842127611894524348310171217657579543367 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanH0) - (((-q11EdgeS003G012082P02AtanDown) * q11EdgeS003G012082P02AtanP6) / (13 : Rat))) = q11EdgeS003G012082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17028809079270162264388525260832635073059118616480198058011467197435509183018444993666608554728028447037472872250786593010408232873585283522290031587765662672057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17028809079270162264388525260832635073059118616480198058011467197435509183018444993666608554728028447037472872250786593010408232873585283522290031587765662672057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G012082P02AtanDown * q11EdgeS003G012082P02AtanH0) + (((-q11EdgeS003G012082P02AtanDown) * q11EdgeS003G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P02AtanUp - q11EdgeS003G012082P02AtanDown)) = q11EdgeS003G012082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c80b3818f8149a14 : q11EdgeS003G012082P02AtanShifted.lo = N3.frac (1988213660609698781525770372778091073099829891052250895367448613661164773705998704803457161871954621846231580799271664408533220507682745742017852962287941733962320490278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55964557cfe3ad64 : q11EdgeS003G012082P02AtanShifted.hi = N3.frac (1988213660623948428691891184870096125510246759153357730331776607353022819215732566964211065029909464598476028035267586169987441001470367819607107301443058110061658745623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanShifted_exact : atanS q11EdgeS003G012082P02AtanReduced = q11EdgeS003G012082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082P02AtanReduced q11EdgeS003G012082P02AtanRatio q11EdgeS003G012082P02AtanIndex q11EdgeS003G012082P02AtanSeries q11EdgeS003G012082P02AtanShifted
    q11EdgeS003G012082P02AtanIndex_exact q11EdgeS003G012082P02AtanRatio_exact q11EdgeS003G012082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G012082P02AtanSeries.lo = N3.frac (-17028809079419580644347923416833914656810811673845438706335117387474891410136418329638342609609437602107386908286507969150842127611894524348310171217657579543367) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5237232a44d124cb
  have hBridge9 : q11EdgeS003G012082P02AtanSeries.hi = N3.frac (-17028809079270162264388525260832635073059118616480198058011467197435509183018444993666608554728028447037472872250786593010408232873585283522290031587765662672057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4bacc900ac55158
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17028809079419580644347923416833914656810811673845438706335117387474891410136418329638342609609437602107386908286507969150842127611894524348310171217657579543367 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1988213660609698781525770372778091073099829891052250895367448613661164773705998704803457161871954621846231580799271664408533220507682745742017852962287941733962320490278284649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G012082P02AtanSeries.lo) = N3.frac (1988213660609698781525770372778091073099829891052250895367448613661164773705998704803457161871954621846231580799271664408533220507682745742017852962287941733962320490278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17028809079270162264388525260832635073059118616480198058011467197435509183018444993666608554728028447037472872250786593010408232873585283522290031587765662672057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1988213660623948428691891184870096125510246759153357730331776607353022819215732566964211065029909464598476028035267586169987441001470367819607107301443058110061658745623941783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G012082P02AtanSeries.hi) = N3.frac (1988213660623948428691891184870096125510246759153357730331776607353022819215732566964211065029909464598476028035267586169987441001470367819607107301443058110061658745623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G012082P02AtanShifted.lo = N3.frac (1988213660609698781525770372778091073099829891052250895367448613661164773705998704803457161871954621846231580799271664408533220507682745742017852962287941733962320490278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80b3818f8149a14
  have hBridge21 : q11EdgeS003G012082P02AtanShifted.hi = N3.frac (1988213660623948428691891184870096125510246759153357730331776607353022819215732566964211065029909464598476028035267586169987441001470367819607107301443058110061658745623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55964557cfe3ad64
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1988213660609698781525770372778091073099829891052250895367448613661164773705998704803457161871954621846231580799271664408533220507682745742017852962287941733962320490278284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1988213660609698781525770372778091073099829891052250895367448613661164773705998704803457161871954621846231580799271664408533220507682745742017852962287941733962320490278284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G012082P02AtanSeries.lo) = q11EdgeS003G012082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1988213660623948428691891184870096125510246759153357730331776607353022819215732566964211065029909464598476028035267586169987441001470367819607107301443058110061658745623941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1988213660623948428691891184870096125510246759153357730331776607353022819215732566964211065029909464598476028035267586169987441001470367819607107301443058110061658745623941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G012082P02AtanSeries.hi) = q11EdgeS003G012082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G012082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_618fbfb47ad13a4a : q11EdgeS003G012082P02AtanPositive.lo = N3.frac (21173159317836548501281077442995302331419186054778568827556005719319594334968969085644394882669977886888200797962585508240241774458261727587496664677171886033423260986522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efb8ed7886ca4be0 : q11EdgeS003G012082P02AtanPositive.hi = N3.frac (21173159317850798148520923195053648239096974987826475264426133033493457307199840377643093959257457012302803695852991606381126840295312321364391014676881706174566191004499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P02AtanPositive_exact : atanP q11EdgeS003G012082P02AtanMagnitude = q11EdgeS003G012082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082P02AtanMagnitude q11EdgeS003G012082P02AtanReduced q11EdgeS003G012082P02AtanShifted q11EdgeS003G012082P02AtanPositive
    q11EdgeS003G012082P02AtanReduced_exact q11EdgeS003G012082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P02AtanMagnitude = N3.frac (9490890348902750034221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (9490890348902750034221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8203326135552750034220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082P02AtanShifted.lo = N3.frac (1988213660609698781525770372778091073099829891052250895367448613661164773705998704803457161871954621846231580799271664408533220507682745742017852962287941733962320490278284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c80b3818f8149a14
  have hBridge24 : q11EdgeS003G012082P02AtanShifted.hi = N3.frac (1988213660623948428691891184870096125510246759153357730331776607353022819215732566964211065029909464598476028035267586169987441001470367819607107301443058110061658745623941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55964557cfe3ad64
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1988213660623948428691891184870096125510246759153357730331776607353022819215732566964211065029909464598476028035267586169987441001470367819607107301443058110061658745623941783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21173159317836548501281077442995302331419186054778568827556005719319594334968969085644394882669977886888200797962585508240241774458261727587496664677171886033423260986522070377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P02AtanShifted.hi) = N3.frac (21173159317836548501281077442995302331419186054778568827556005719319594334968969085644394882669977886888200797962585508240241774458261727587496664677171886033423260986522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1988213660609698781525770372778091073099829891052250895367448613661164773705998704803457161871954621846231580799271664408533220507682745742017852962287941733962320490278284649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21173159317850798148520923195053648239096974987826475264426133033493457307199840377643093959257457012302803695852991606381126840295312321364391014676881706174566191004499448471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P02AtanShifted.lo) = N3.frac (21173159317850798148520923195053648239096974987826475264426133033493457307199840377643093959257457012302803695852991606381126840295312321364391014676881706174566191004499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082P02AtanPositive.lo = N3.frac (21173159317836548501281077442995302331419186054778568827556005719319594334968969085644394882669977886888200797962585508240241774458261727587496664677171886033423260986522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_618fbfb47ad13a4a
  have hBridge46 : q11EdgeS003G012082P02AtanPositive.hi = N3.frac (21173159317850798148520923195053648239096974987826475264426133033493457307199840377643093959257457012302803695852991606381126840295312321364391014676881706174566191004499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efb8ed7886ca4be0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21173159317836548501281077442995302331419186054778568827556005719319594334968969085644394882669977886888200797962585508240241774458261727587496664677171886033423260986522070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21173159317836548501281077442995302331419186054778568827556005719319594334968969085644394882669977886888200797962585508240241774458261727587496664677171886033423260986522070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P02AtanShifted.hi) = q11EdgeS003G012082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21173159317850798148520923195053648239096974987826475264426133033493457307199840377643093959257457012302803695852991606381126840295312321364391014676881706174566191004499448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21173159317850798148520923195053648239096974987826475264426133033493457307199840377643093959257457012302803695852991606381126840295312321364391014676881706174566191004499448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P02AtanShifted.lo) = q11EdgeS003G012082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082P02AtanValue_exact : atanI q11EdgeS003G012082P02AtanArgument = q11EdgeS003G012082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082P02AtanArgument q11EdgeS003G012082P02AtanMagnitude q11EdgeS003G012082P02AtanPositive q11EdgeS003G012082P02AtanValue
    q11EdgeS003G012082P02AtanMagnitude_exact q11EdgeS003G012082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P02AtanArgument = N3.frac (9490890348902750034221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (9490890348902750034221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9490890348902750034221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P02AtanPositive.lo = N3.frac (21173159317836548501281077442995302331419186054778568827556005719319594334968969085644394882669977886888200797962585508240241774458261727587496664677171886033423260986522070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_618fbfb47ad13a4a
  have hBridge10 : q11EdgeS003G012082P02AtanPositive.hi = N3.frac (21173159317850798148520923195053648239096974987826475264426133033493457307199840377643093959257457012302803695852991606381126840295312321364391014676881706174566191004499448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efb8ed7886ca4be0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1578850717094 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21173159317836548501281077442995302331419186054778568827556005719319594334968969085644394882669977886888200797962585508240241774458261727587496664677171886033423260986522070377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1173280925200312223262229682959851232303659524005038861083082281597607255372711937727809363288306337113806657760889671385682820407034324071287895291151580872957197164899991552 rfl
  have hInt13 : (21173159317836548501281077442995302331419186054778568827556005719319594334968969085644394882669977886888200797962585508240241774458261727587496664677171886033423260986522070377 : Int) * 1099511627776 < ((1578850717094 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13571707068067858830212183306400069148856204572395946483144403685991427430532144594743880767593728938772362410891704668475336311703906428937430457235192611127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G012082P02AtanPositive.lo) = N3.frac (1578850717094) 1099511627776 := root129_rdn_cert (1578850717094 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1578850717096 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21173159317850798148520923195053648239096974987826475264426133033493457307199840377643093959257457012302803695852991606381126840295312321364391014676881706174566191004499448471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2095945763848729502618628170473856747205682819625919432518629585547352913705681578343383677437154201354763009669641447349090022796536117220979013805060442013317128443444330495 rfl
  have hInt17 : (21173159317850798148520923195053648239096974987826475264426133033493457307199840377643093959257457012302803695852991606381126840295312321364391014676881706174566191004499448471 : Int) * 1099511627776 ≤ (1578850717096 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12649042229419441550855784818886063633954181276775065911708856382041681772199174954128306453444881074531406058982952892511929109314404635787739338721283749986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G012082P02AtanPositive.hi) = N3.frac (1578850717096) 1099511627776 := root129_rup_cert (1578850717096 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082P02AtanValue.lo = N3.frac (789425358547) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G012082P02AtanValue.hi = N3.frac (197356339637) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1578850717094 : Int) * 549755813888 = (789425358547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082P02AtanPositive.lo) = q11EdgeS003G012082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1578850717096 : Int) * 137438953472 = (197356339637 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082P02AtanPositive.hi) = q11EdgeS003G012082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082P02 : EV := ⟨⟨((-345726619201 : Rat) / 1099511627776), ((-345726619197 : Rat) / 1099511627776)⟩, ⟨((1401761121863 : Rat) / 2199023255552), ((1401761121865 : Rat) / 2199023255552)⟩, ⟨((789425358547 : Rat) / 549755813888), ((197356339637 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G012082P02AtU_exact : edge q11EdgeS003G012082P02U q11EdgeS003G012082Y = q11EdgeS003G012082P02 := by
  refine q11Edge082_exact q11EdgeS003G012082P02U q11EdgeS003G012082Y q11EdgeS003G012082P02LogArgument q11EdgeS003G012082P02AtanArgument q11EdgeS003G012082P02LogValue q11EdgeS003G012082P02AtanValue q11EdgeS003G012082P02
    q11EdgeS003G012082P02LogArgument_exact q11EdgeS003G012082P02AtanArgument_exact q11EdgeS003G012082P02LogValue_exact q11EdgeS003G012082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P02U = N3.frac (9490890348902750034221) (5063226162868732645000) := rfl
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
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (9490890348902750034221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9490890348902750034221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082P02LogValue.lo = N3.frac (1401761121863) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G012082P02LogValue.hi = N3.frac (1401761121865) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1401761121863 : Int) * (2199023255552 : Int) = (1401761121863 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.lo) = N3.frac (1401761121863) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1401761121865 : Int) * (2199023255552 : Int) = (1401761121865 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.hi) = N3.frac (1401761121865) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082P02AtanValue.lo = N3.frac (789425358547) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G012082P02AtanValue.hi = N3.frac (197356339637) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1401761121863 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-797262133689 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.lo) - (1 : Rat)) = N3.frac (-797262133689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9490890348902750034221 : Int) * (-797262133689 : Int) * (11134152080267661440636199895040000 : Int) = (-7566727490174544152242852226971269 : Int) * 5063226162868732645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7566727490174544152242852226971269) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (789425358547 : Int) * (4349278156354555250248515584 : Int) = (1588181001212671490628828125 : Int) * 1012645232573746529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082P02AtanValue.lo) = N3.frac (1588181001212671490628828125) (4349278156354555250248515584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7566727490174544152242852226971269 : Int) * 4349278156354555250248515584 + (1588181001212671490628828125 : Int) * 11134152080267661440636199895040000) * (11134152080267661440636199895040000 : Int) = (-3500984127070105136233052226971269 : Int) * 11134152080267661440636199895040000 * 4349278156354555250248515584 := rfl
  have hBridge57 : ((q11EdgeS003G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P02AtanValue.lo)) = N3.frac (-3500984127070105136233052226971269) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1401761121865 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-797262133687 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.hi) - (1 : Rat)) = N3.frac (-797262133687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9490890348902750034221 : Int) * (-797262133687 : Int) * (11134152080267661440636199895040000 : Int) = (-7566727490155562371545046726902827 : Int) * 5063226162868732645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7566727490155562371545046726902827) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1087319539088638812562128896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (197356339637 : Int) * (1087319539088638812562128896 : Int) = (397045250303670827428046875 : Int) * 1012645232573746529 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082P02AtanValue.hi) = N3.frac (397045250303670827428046875) (1087319539088638812562128896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087319539088638812562128896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7566727490155562371545046726902827 : Int) * 1087319539088638812562128896 + (397045250303670827428046875 : Int) * 11134152080267661440636199895040000) * (11134152080267661440636199895040000 : Int) = (-3500984127045973098681846726902827 : Int) * 11134152080267661440636199895040000 * 1087319539088638812562128896 := rfl
  have hBridge77 : ((q11EdgeS003G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P02AtanValue.hi)) = N3.frac (-3500984127045973098681846726902827) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11134152080267661440636199895040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-345726619201 : Int) * 11134152080267661440636199895040000 ≤ (-3500984127070105136233052226971269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7930049034561057318208460088672256 rfl
  have hInt80 : (-3500984127070105136233052226971269 : Int) * 1099511627776 < ((-345726619201 : Int)+1) * 11134152080267661440636199895040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3204103045706604122427739806367743 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P02AtanValue.lo))) = N3.frac (-345726619201) 1099511627776 := root129_rdn_cert (-345726619201 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11134152080267661440636199895040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-345726619197 : Int)-1) * 11134152080267661440636199895040000 < (-3500984127045973098681846726902827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061048683235589327636603231797247 rfl
  have hInt84 : (-3500984127045973098681846726902827 : Int) * 1099511627776 ≤ (-345726619197 : Int) * 11134152080267661440636199895040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10073103397032072112999596663242752 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P02AtanValue.hi))) = N3.frac (-345726619197) 1099511627776 := root129_rup_cert (-345726619197 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082P02.g.lo = N3.frac (-345726619201) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-345726619201 : Int) * 1099511627776 = (-345726619201 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P02AtanValue.lo))) = q11EdgeS003G012082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082P02.g.hi = N3.frac (-345726619197) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-345726619197 : Int) * 1099511627776 = (-345726619197 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P02AtanValue.hi))) = q11EdgeS003G012082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082P02.l.lo = N3.frac (1401761121863) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1401761121863 : Int) * 2199023255552 = (1401761121863 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.lo) = q11EdgeS003G012082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082P02.l.hi = N3.frac (1401761121865) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1401761121865 : Int) * 2199023255552 = (1401761121865 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P02LogValue.hi) = q11EdgeS003G012082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082P02.a.lo = N3.frac (789425358547) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (789425358547 : Int) * 549755813888 = (789425358547 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G012082P02AtanValue.lo = q11EdgeS003G012082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082P02.a.hi = N3.frac (197356339637) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (197356339637 : Int) * 137438953472 = (197356339637 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G012082P02AtanValue.hi = q11EdgeS003G012082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082P02_exact : edge (q11EdgeS003G012082X - pinnedEdge 2) q11EdgeS003G012082Y = q11EdgeS003G012082P02 := by
  rw [q11EdgeS003G012082P02U_exact]
  exact q11EdgeS003G012082P02AtU_exact

end Li2Lean.P0.Q11Data
end
