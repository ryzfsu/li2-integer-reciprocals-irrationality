/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G017.Coordinates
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
def q11EdgeS004G017082P04U : Rat := ((479482447708794868811 : Rat) / 354871197835153445000)
def q11EdgeS004G017082P04LogArgument : Rat := ((299340542213107262278380937086802700553721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082P04AtanArgument : Rat := ((479482447708794868811 : Rat) / 263509249462500000000)
theorem q11EdgeS004G017082P04U_exact : q11EdgeS004G017082X - pinnedEdge 4 = q11EdgeS004G017082P04U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 32 - (24 : Int) * 354871197835153445000) * (354871197835153445000 : Int) = (479482447708794868811 : Int) * 354871197835153445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G017082X - pinnedEdge 4) = N3.frac (479482447708794868811) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082P04U = N3.frac (479482447708794868811) (354871197835153445000) := rfl
  have hInt9 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (479482447708794868811 : Int) * 354871197835153445000 = (479482447708794868811 : Int) * 354871197835153445000 := rfl
  have hBridge12 : (q11EdgeS004G017082X - pinnedEdge 4) = q11EdgeS004G017082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082P04LogArgument_exact : q11EdgeS004G017082P04U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082P04LogArgument := by
  have hBridge1 : q11EdgeS004G017082P04U = N3.frac (479482447708794868811) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479482447708794868811 : Int) * (479482447708794868811 : Int) * (125933567052956615109128606695368025000000 : Int) = (229903417660817205739474687086802700553721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082P04U * q11EdgeS004G017082P04U) = N3.frac (229903417660817205739474687086802700553721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04U ^ 2) = (q11EdgeS004G017082P04U * q11EdgeS004G017082P04U) := pow_two q11EdgeS004G017082P04U
  have hBridge8 : (q11EdgeS004G017082P04U ^ 2) = N3.frac (229903417660817205739474687086802700553721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt10 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52701849892500000 : Int) * (52701849892500000 : Int) * (5037342682118264604365144267814721 : Int) = (2777484982091602261556250000000000 : Int) * 70974239567030689 * 70974239567030689 := rfl
  have hBridge14 : (q11EdgeS004G017082Y * q11EdgeS004G017082Y) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G017082Y ^ 2) = (q11EdgeS004G017082Y * q11EdgeS004G017082Y) := pow_two q11EdgeS004G017082Y
  have hBridge16 : (q11EdgeS004G017082Y ^ 2) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := hBridge15.trans hBridge14
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((229903417660817205739474687086802700553721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (299340542213107262278380937086802700553721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082P04U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (299340542213107262278380937086802700553721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082P04LogArgument = N3.frac (299340542213107262278380937086802700553721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (299340542213107262278380937086802700553721 : Int) * 125933567052956615109128606695368025000000 = (299340542213107262278380937086802700553721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082P04U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082P04AtanArgument_exact : q11EdgeS004G017082P04U / q11EdgeS004G017082Y = q11EdgeS004G017082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G017082P04U = N3.frac (479482447708794868811) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (479482447708794868811 : Int) * 70974239567030689 * (263509249462500000000 : Int) = (479482447708794868811 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082P04U / q11EdgeS004G017082Y) = N3.frac (479482447708794868811) (263509249462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082P04AtanArgument = N3.frac (479482447708794868811) (263509249462500000000) := rfl
  have hInt10 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (479482447708794868811 : Int) * 263509249462500000000 = (479482447708794868811 : Int) * 263509249462500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082P04U / q11EdgeS004G017082Y) = q11EdgeS004G017082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082P04LogK : Int := 1
def q11EdgeS004G017082P04LogDown : Rat := ((653377043409 : Rat) / 549755813888)
def q11EdgeS004G017082P04LogUp : Rat := ((1306754086819 : Rat) / 1099511627776)
def q11EdgeS004G017082P04LogY : Rat := ((103621229521 : Rat) / 1203132857297)
theorem q11EdgeS004G017082P04LogK_exact : logRed q11EdgeS004G017082P04LogArgument = q11EdgeS004G017082P04LogK := by
  have hBridge1 : q11EdgeS004G017082P04LogArgument = N3.frac (299340542213107262278380937086802700553721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (20326318241808596266994457587689841796681 : Int) * 299340542213107262278380937086802700553721 + (-48315086009916282969580780995560701556168 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082P04LogArgument.num = (299340542213107262278380937086802700553721 : Int) ∧ q11EdgeS004G017082P04LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (20326318241808596266994457587689841796681) (-48315086009916282969580780995560701556168) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 299340542213107262278380937086802700553721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (299340542213107262278380937086802700553721 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 299340542213107262278380937086802700553721 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 125933567052956615109128606695368025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (125933567052956615109128606695368025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 125933567052956615109128606695368025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (251867134105913230218257213390736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (299340542213107262278380937086802700553721 : Int) * 1 * (251867134105913230218257213390736050000000 : Int) = (299340542213107262278380937086802700553721 : Int) * 125933567052956615109128606695368025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082P04LogArgument / pow2z (1 : Int)) = N3.frac (299340542213107262278380937086802700553721) (251867134105913230218257213390736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (251867134105913230218257213390736050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251867134105913230218257213390736049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (299340542213107262278380937086802700553721 : Int) * 3 ≤ (4 : Int) * 251867134105913230218257213390736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109446909784331134037886042302536098338837 rfl
  have hBridge42 : (q11EdgeS004G017082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (251867134105913230218257213390736050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251867134105913230218257213390736049999999 rfl
  have hInt45 : (2 : Int) * 251867134105913230218257213390736050000000 ≤ (299340542213107262278380937086802700553721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394287358427495326398628384478936001661163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G017082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 299340542213107262278380937086802700553721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G017082P04LogDown_exact : rdn (q11EdgeS004G017082P04LogArgument / pow2z q11EdgeS004G017082P04LogK) = q11EdgeS004G017082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P04LogArgument = N3.frac (299340542213107262278380937086802700553721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251867134105913230218257213390736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (299340542213107262278380937086802700553721 : Int) * 1 * (251867134105913230218257213390736050000000 : Int) = (299340542213107262278380937086802700553721 : Int) * 125933567052956615109128606695368025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P04LogArgument / pow2z q11EdgeS004G017082P04LogK) = N3.frac (299340542213107262278380937086802700553721) (251867134105913230218257213390736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (251867134105913230218257213390736050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1306754086818 : Int) * 251867134105913230218257213390736050000000 ≤ (299340542213107262278380937086802700553721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44621382786278874266036254552084343754496 rfl
  have hInt18 : (299340542213107262278380937086802700553721 : Int) * 1099511627776 < ((1306754086818 : Int)+1) * 251867134105913230218257213390736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207245751319634355952220958838651706245503 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082P04LogArgument / pow2z q11EdgeS004G017082P04LogK)) = N3.frac (1306754086818) 1099511627776 := root129_rdn_cert (1306754086818 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P04LogDown = N3.frac (653377043409) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1306754086818 : Int) * 549755813888 = (653377043409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082P04LogArgument / pow2z q11EdgeS004G017082P04LogK)) = q11EdgeS004G017082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P04LogUp_exact : rup (q11EdgeS004G017082P04LogArgument / pow2z q11EdgeS004G017082P04LogK) = q11EdgeS004G017082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P04LogArgument = N3.frac (299340542213107262278380937086802700553721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251867134105913230218257213390736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (299340542213107262278380937086802700553721 : Int) * 1 * (251867134105913230218257213390736050000000 : Int) = (299340542213107262278380937086802700553721 : Int) * 125933567052956615109128606695368025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P04LogArgument / pow2z q11EdgeS004G017082P04LogK) = N3.frac (299340542213107262278380937086802700553721) (251867134105913230218257213390736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (251867134105913230218257213390736050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1306754086819 : Int)-1) * 251867134105913230218257213390736050000000 < (299340542213107262278380937086802700553721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44621382786278874266036254552084343754495 rfl
  have hInt18 : (299340542213107262278380937086802700553721 : Int) * 1099511627776 ≤ (1306754086819 : Int) * 251867134105913230218257213390736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207245751319634355952220958838651706245504 rfl
  have hBridge19 : (rup (q11EdgeS004G017082P04LogArgument / pow2z q11EdgeS004G017082P04LogK)) = N3.frac (1306754086819) 1099511627776 := root129_rup_cert (1306754086819 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P04LogUp = N3.frac (1306754086819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1306754086819 : Int) * 1099511627776 = (1306754086819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082P04LogArgument / pow2z q11EdgeS004G017082P04LogK)) = q11EdgeS004G017082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P04LogY_exact : logCoordinate q11EdgeS004G017082P04LogDown = q11EdgeS004G017082P04LogY := by
  have hBridge1 : q11EdgeS004G017082P04LogDown = N3.frac (653377043409) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((653377043409 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (103621229521 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082P04LogDown - (1 : Rat)) = N3.frac (103621229521) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((653377043409 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1203132857297 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082P04LogDown + (1 : Rat)) = N3.frac (1203132857297) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103621229521 : Int) * 549755813888 * (1203132857297 : Int) = (103621229521 : Int) * 549755813888 * (1203132857297 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082P04LogDown - (1 : Rat)) / (q11EdgeS004G017082P04LogDown + (1 : Rat))) = N3.frac (103621229521) (1203132857297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082P04LogDown = ((q11EdgeS004G017082P04LogDown - (1 : Rat)) / (q11EdgeS004G017082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082P04LogDown = N3.frac (103621229521) (1203132857297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt23 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103621229521 : Int) * 1203132857297 = (103621229521 : Int) * 1203132857297 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082P04LogDown = q11EdgeS004G017082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082P04LogH0 : Rat := ((3153685384650719108931923402567567307279593339338527525408926476972350419551590074708220404109082862031260274408448273148596 : Rat) / 3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255)
def q11EdgeS004G017082P04LogH1 : Rat := ((727665013575767883911678490302794012054889406582695870079360833380197751097856612523989133922568901 : Rat) / 2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695)
def q11EdgeS004G017082P04LogH2 : Rat := ((301873495136326177579031358770772322353890330038419229965736397955546952096 : Rat) / 1501366508205484734374124148533386994869468597628896530258862758130646627855)
def q11EdgeS004G017082P04LogH3 : Rat := ((29806090386170251354867397679847671078561706574105 : Rat) / 207438586458120148288321670610323974968216142096419)
def q11EdgeS004G017082P04LogH4 : Rat := ((16019451628251070884613268 : Rat) / 143305338558456693248474691)
def q11EdgeS004G017082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P04LogP1 : Rat := ((10737359207443761889441 : Rat) / 1447528672307643366146209)
def q11EdgeS004G017082P04LogP2 : Rat := ((115290882749677330467806999481094246307292481 : Rat) / 2095339257152728770589107783942666413820365071681)
def q11EdgeS004G017082P04LogP3 : Rat := ((1237919621426567060542006708578850518535787961406740515465572593121 : Rat) / 3033063652940373200755806360673509080544381005310902081331035875011407329)
def q11EdgeS004G017082P04LogP4 : Rat := ((13291987645199845852093982969235300835225615196447769804125788533730842990757320879135361 : Rat) / 4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761)
def q11EdgeS004G017082P04LogP5 : Rat := ((142720845927415291766822400193387027681259681725373339210043886818539383443641947090753582645446953991755623201 : Rat) / 6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049)
def q11EdgeS004G017082P04LogP6 : Rat := ((1532444989112895109016449455666224181694237576129041834748724806884086272689818817311131588765602231008766130370599834095412216520641 : Rat) / 9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241)
theorem q11EdgeS004G017082P04LogH6_exact : hsum (q11EdgeS004G017082P04LogY ^ 2) 6 0 = q11EdgeS004G017082P04LogH6 := by
  have hBridge1 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt2 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge6 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge8 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082P04LogH5_exact : hsum (q11EdgeS004G017082P04LogY ^ 2) 5 1 = q11EdgeS004G017082P04LogH5 := by
  have hBridge1 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt2 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge6 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge8 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10737359207443761889441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1447528672307643366146209 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH6)) = q11EdgeS004G017082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 5 0 q11EdgeS004G017082P04LogH6 q11EdgeS004G017082P04LogH5 q11EdgeS004G017082P04LogH6_exact hBridge32
theorem q11EdgeS004G017082P04LogH4_exact : hsum (q11EdgeS004G017082P04LogY ^ 2) 4 2 = q11EdgeS004G017082P04LogH4 := by
  have hBridge1 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt2 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge6 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge8 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P04LogH4 = N3.frac (16019451628251070884613268) (143305338558456693248474691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15922815395384077027608299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10737359207443761889441 : Int) * (1 : Int) * (15922815395384077027608299 : Int) = (10737359207443761889441 : Int) * 1447528672307643366146209 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH5) = N3.frac (10737359207443761889441) (15922815395384077027608299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15922815395384077027608299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (143305338558456693248474691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15922815395384077027608299 + (10737359207443761889441 : Int) * 9) * (143305338558456693248474691 : Int) = (16019451628251070884613268 : Int) * 9 * 15922815395384077027608299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH5)) = N3.frac (16019451628251070884613268) (143305338558456693248474691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143305338558456693248474691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143305338558456693248474691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16019451628251070884613268 : Int) * 143305338558456693248474691 = (16019451628251070884613268 : Int) * 143305338558456693248474691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH5)) = q11EdgeS004G017082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 4 1 q11EdgeS004G017082P04LogH5 q11EdgeS004G017082P04LogH4 q11EdgeS004G017082P04LogH5_exact hBridge32
theorem q11EdgeS004G017082P04LogH3_exact : hsum (q11EdgeS004G017082P04LogY ^ 2) 3 3 = q11EdgeS004G017082P04LogH3 := by
  have hBridge1 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt2 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge6 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge8 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P04LogH3 = N3.frac (29806090386170251354867397679847671078561706574105) (207438586458120148288321670610323974968216142096419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P04LogH4 = N3.frac (16019451628251070884613268) (143305338558456693248474691) := rfl
  have hInt19 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (143305338558456693248474691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207438586458120148288321670610323974968216142096419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10737359207443761889441 : Int) * (16019451628251070884613268 : Int) * (207438586458120148288321670610323974968216142096419 : Int) = (172006606438801599392873306944246083102257703188 : Int) * 1447528672307643366146209 * 143305338558456693248474691 := rfl
  have hBridge23 : ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH4) = N3.frac (172006606438801599392873306944246083102257703188) (207438586458120148288321670610323974968216142096419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207438586458120148288321670610323974968216142096419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207438586458120148288321670610323974968216142096419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207438586458120148288321670610323974968216142096419 + (172006606438801599392873306944246083102257703188 : Int) * 7) * (207438586458120148288321670610323974968216142096419 : Int) = (29806090386170251354867397679847671078561706574105 : Int) * 7 * 207438586458120148288321670610323974968216142096419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH4)) = N3.frac (29806090386170251354867397679847671078561706574105) (207438586458120148288321670610323974968216142096419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207438586458120148288321670610323974968216142096419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207438586458120148288321670610323974968216142096419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29806090386170251354867397679847671078561706574105 : Int) * 207438586458120148288321670610323974968216142096419 = (29806090386170251354867397679847671078561706574105 : Int) * 207438586458120148288321670610323974968216142096419 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH4)) = q11EdgeS004G017082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 3 2 q11EdgeS004G017082P04LogH4 q11EdgeS004G017082P04LogH3 q11EdgeS004G017082P04LogH4_exact hBridge32
theorem q11EdgeS004G017082P04LogH2_exact : hsum (q11EdgeS004G017082P04LogY ^ 2) 2 4 = q11EdgeS004G017082P04LogH2 := by
  have hBridge1 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt2 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge6 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge8 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P04LogH2 = N3.frac (301873495136326177579031358770772322353890330038419229965736397955546952096) (1501366508205484734374124148533386994869468597628896530258862758130646627855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P04LogH3 = N3.frac (29806090386170251354867397679847671078561706574105) (207438586458120148288321670610323974968216142096419) := rfl
  have hInt19 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (207438586458120148288321670610323974968216142096419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (300273301641096946874824829706677398973893719525779306051772551626129325571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10737359207443761889441 : Int) * (29806090386170251354867397679847671078561706574105 : Int) * (300273301641096946874824829706677398973893719525779306051772551626129325571 : Int) = (320038699045846140841305812818984675999322102527984782792769265883525305 : Int) * 1447528672307643366146209 * 207438586458120148288321670610323974968216142096419 := rfl
  have hBridge23 : ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH3) = N3.frac (320038699045846140841305812818984675999322102527984782792769265883525305) (300273301641096946874824829706677398973893719525779306051772551626129325571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (300273301641096946874824829706677398973893719525779306051772551626129325571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1501366508205484734374124148533386994869468597628896530258862758130646627855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 300273301641096946874824829706677398973893719525779306051772551626129325571 + (320038699045846140841305812818984675999322102527984782792769265883525305 : Int) * 5) * (1501366508205484734374124148533386994869468597628896530258862758130646627855 : Int) = (301873495136326177579031358770772322353890330038419229965736397955546952096 : Int) * 5 * 300273301641096946874824829706677398973893719525779306051772551626129325571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH3)) = N3.frac (301873495136326177579031358770772322353890330038419229965736397955546952096) (1501366508205484734374124148533386994869468597628896530258862758130646627855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1501366508205484734374124148533386994869468597628896530258862758130646627855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1501366508205484734374124148533386994869468597628896530258862758130646627855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (301873495136326177579031358770772322353890330038419229965736397955546952096 : Int) * 1501366508205484734374124148533386994869468597628896530258862758130646627855 = (301873495136326177579031358770772322353890330038419229965736397955546952096 : Int) * 1501366508205484734374124148533386994869468597628896530258862758130646627855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH3)) = q11EdgeS004G017082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 2 3 q11EdgeS004G017082P04LogH3 q11EdgeS004G017082P04LogH2 q11EdgeS004G017082P04LogH3_exact hBridge32
theorem q11EdgeS004G017082P04LogH1_exact : hsum (q11EdgeS004G017082P04LogY ^ 2) 1 5 = q11EdgeS004G017082P04LogH1 := by
  have hBridge1 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt2 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge6 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge8 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P04LogH1 = N3.frac (727665013575767883911678490302794012054889406582695870079360833380197751097856612523989133922568901) (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P04LogH2 = N3.frac (301873495136326177579031358770772322353890330038419229965736397955546952096) (1501366508205484734374124148533386994869468597628896530258862758130646627855) := rfl
  have hInt19 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1501366508205484734374124148533386994869468597628896530258862758130646627855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10737359207443761889441 : Int) * (301873495136326177579031358770772322353890330038419229965736397955546952096 : Int) * (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 : Int) = (3241324152485261555557183958676812644798023720480879276113198002733471512456472552860709675218336 : Int) * 1447528672307643366146209 * 1501366508205484734374124148533386994869468597628896530258862758130646627855 := rfl
  have hBridge23 : ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH2) = N3.frac (3241324152485261555557183958676812644798023720480879276113198002733471512456472552860709675218336) (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 + (3241324152485261555557183958676812644798023720480879276113198002733471512456472552860709675218336 : Int) * 3) * (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 : Int) = (727665013575767883911678490302794012054889406582695870079360833380197751097856612523989133922568901 : Int) * 3 * 2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH2)) = N3.frac (727665013575767883911678490302794012054889406582695870079360833380197751097856612523989133922568901) (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (727665013575767883911678490302794012054889406582695870079360833380197751097856612523989133922568901 : Int) * 2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 = (727665013575767883911678490302794012054889406582695870079360833380197751097856612523989133922568901 : Int) * 2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH2)) = q11EdgeS004G017082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 1 4 q11EdgeS004G017082P04LogH2 q11EdgeS004G017082P04LogH1 q11EdgeS004G017082P04LogH2_exact hBridge32
theorem q11EdgeS004G017082P04LogH0_exact : hsum (q11EdgeS004G017082P04LogY ^ 2) 0 6 = q11EdgeS004G017082P04LogH0 := by
  have hBridge1 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt2 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge6 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge8 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P04LogH0 = N3.frac (3153685384650719108931923402567567307279593339338527525408926476972350419551590074708220404109082862031260274408448273148596) (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P04LogH1 = N3.frac (727665013575767883911678490302794012054889406582695870079360833380197751097856612523989133922568901) (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695) := rfl
  have hInt19 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10737359207443761889441 : Int) * (727665013575767883911678490302794012054889406582695870079360833380197751097856612523989133922568901 : Int) * (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 : Int) = (7813200633452461281718461884453658295984522026128374561544933247291943876269673993191690117950392456252253870300266874341 : Int) * 1447528672307643366146209 * 2173271068269847867068363919032351598230274148586644972409742906132392838756200419913385272742051695 := rfl
  have hBridge23 : ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH1) = N3.frac (7813200633452461281718461884453658295984522026128374561544933247291943876269673993191690117950392456252253870300266874341) (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 + (7813200633452461281718461884453658295984522026128374561544933247291943876269673993191690117950392456252253870300266874341 : Int) * 1) * (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 : Int) = (3153685384650719108931923402567567307279593339338527525408926476972350419551590074708220404109082862031260274408448273148596 : Int) * 1 * 3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH1)) = N3.frac (3153685384650719108931923402567567307279593339338527525408926476972350419551590074708220404109082862031260274408448273148596) (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3153685384650719108931923402567567307279593339338527525408926476972350419551590074708220404109082862031260274408448273148596 : Int) * 3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 = (3153685384650719108931923402567567307279593339338527525408926476972350419551590074708220404109082862031260274408448273148596 : Int) * 3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P04LogY ^ 2) * q11EdgeS004G017082P04LogH1)) = q11EdgeS004G017082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 0 5 q11EdgeS004G017082P04LogH1 q11EdgeS004G017082P04LogH0 q11EdgeS004G017082P04LogH1_exact hBridge32
theorem q11EdgeS004G017082P04LogP0_exact : (q11EdgeS004G017082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P04LogP0 := by
  have hBridge1 : q11EdgeS004G017082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082P04LogP1_exact : (q11EdgeS004G017082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P04LogP1 := by
  have hBridge1 : q11EdgeS004G017082P04LogP1 = N3.frac (10737359207443761889441) (1447528672307643366146209) := rfl
  have hBridge2 : q11EdgeS004G017082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt4 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge8 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge10 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10737359207443761889441 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1 * 1447528672307643366146209 := rfl
  have hBridge15 : (q11EdgeS004G017082P04LogP0 * (q11EdgeS004G017082P04LogY ^ 2)) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10737359207443761889441 : Int) * 1447528672307643366146209 = (10737359207443761889441 : Int) * 1447528672307643366146209 := rfl
  have hBridge19 : (q11EdgeS004G017082P04LogP0 * (q11EdgeS004G017082P04LogY ^ 2)) = q11EdgeS004G017082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 0 q11EdgeS004G017082P04LogP0 q11EdgeS004G017082P04LogP1 q11EdgeS004G017082P04LogP0_exact hBridge19
theorem q11EdgeS004G017082P04LogP2_exact : (q11EdgeS004G017082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P04LogP2 := by
  have hBridge1 : q11EdgeS004G017082P04LogP2 = N3.frac (115290882749677330467806999481094246307292481) (2095339257152728770589107783942666413820365071681) := rfl
  have hBridge2 : q11EdgeS004G017082P04LogP1 = N3.frac (10737359207443761889441) (1447528672307643366146209) := rfl
  have hBridge3 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt4 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge8 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge10 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge9.trans hBridge8
  have hInt11 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2095339257152728770589107783942666413820365071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10737359207443761889441 : Int) * (10737359207443761889441 : Int) * (2095339257152728770589107783942666413820365071681 : Int) = (115290882749677330467806999481094246307292481 : Int) * 1447528672307643366146209 * 1447528672307643366146209 := rfl
  have hBridge15 : (q11EdgeS004G017082P04LogP1 * (q11EdgeS004G017082P04LogY ^ 2)) = N3.frac (115290882749677330467806999481094246307292481) (2095339257152728770589107783942666413820365071681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2095339257152728770589107783942666413820365071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2095339257152728770589107783942666413820365071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115290882749677330467806999481094246307292481 : Int) * 2095339257152728770589107783942666413820365071681 = (115290882749677330467806999481094246307292481 : Int) * 2095339257152728770589107783942666413820365071681 := rfl
  have hBridge19 : (q11EdgeS004G017082P04LogP1 * (q11EdgeS004G017082P04LogY ^ 2)) = q11EdgeS004G017082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 1 q11EdgeS004G017082P04LogP1 q11EdgeS004G017082P04LogP2 q11EdgeS004G017082P04LogP1_exact hBridge19
theorem q11EdgeS004G017082P04LogP3_exact : (q11EdgeS004G017082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P04LogP3 := by
  have hBridge1 : q11EdgeS004G017082P04LogP3 = N3.frac (1237919621426567060542006708578850518535787961406740515465572593121) (3033063652940373200755806360673509080544381005310902081331035875011407329) := rfl
  have hBridge2 : q11EdgeS004G017082P04LogP2 = N3.frac (115290882749677330467806999481094246307292481) (2095339257152728770589107783942666413820365071681) := rfl
  have hBridge3 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt4 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge8 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge10 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge9.trans hBridge8
  have hInt11 : (2095339257152728770589107783942666413820365071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3033063652940373200755806360673509080544381005310902081331035875011407329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115290882749677330467806999481094246307292481 : Int) * (10737359207443761889441 : Int) * (3033063652940373200755806360673509080544381005310902081331035875011407329 : Int) = (1237919621426567060542006708578850518535787961406740515465572593121 : Int) * 2095339257152728770589107783942666413820365071681 * 1447528672307643366146209 := rfl
  have hBridge15 : (q11EdgeS004G017082P04LogP2 * (q11EdgeS004G017082P04LogY ^ 2)) = N3.frac (1237919621426567060542006708578850518535787961406740515465572593121) (3033063652940373200755806360673509080544381005310902081331035875011407329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3033063652940373200755806360673509080544381005310902081331035875011407329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3033063652940373200755806360673509080544381005310902081331035875011407329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1237919621426567060542006708578850518535787961406740515465572593121 : Int) * 3033063652940373200755806360673509080544381005310902081331035875011407329 = (1237919621426567060542006708578850518535787961406740515465572593121 : Int) * 3033063652940373200755806360673509080544381005310902081331035875011407329 := rfl
  have hBridge19 : (q11EdgeS004G017082P04LogP2 * (q11EdgeS004G017082P04LogY ^ 2)) = q11EdgeS004G017082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 2 q11EdgeS004G017082P04LogP2 q11EdgeS004G017082P04LogP3 q11EdgeS004G017082P04LogP2_exact hBridge19
theorem q11EdgeS004G017082P04LogP4_exact : (q11EdgeS004G017082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P04LogP4 := by
  have hBridge1 : q11EdgeS004G017082P04LogP4 = N3.frac (13291987645199845852093982969235300835225615196447769804125788533730842990757320879135361) (4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761) := rfl
  have hBridge2 : q11EdgeS004G017082P04LogP3 = N3.frac (1237919621426567060542006708578850518535787961406740515465572593121) (3033063652940373200755806360673509080544381005310902081331035875011407329) := rfl
  have hBridge3 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt4 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge8 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge10 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge9.trans hBridge8
  have hInt11 : (3033063652940373200755806360673509080544381005310902081331035875011407329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1237919621426567060542006708578850518535787961406740515465572593121 : Int) * (10737359207443761889441 : Int) * (4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761 : Int) = (13291987645199845852093982969235300835225615196447769804125788533730842990757320879135361 : Int) * 3033063652940373200755806360673509080544381005310902081331035875011407329 * 1447528672307643366146209 := rfl
  have hBridge15 : (q11EdgeS004G017082P04LogP3 * (q11EdgeS004G017082P04LogY ^ 2)) = N3.frac (13291987645199845852093982969235300835225615196447769804125788533730842990757320879135361) (4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13291987645199845852093982969235300835225615196447769804125788533730842990757320879135361 : Int) * 4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761 = (13291987645199845852093982969235300835225615196447769804125788533730842990757320879135361 : Int) * 4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761 := rfl
  have hBridge19 : (q11EdgeS004G017082P04LogP3 * (q11EdgeS004G017082P04LogY ^ 2)) = q11EdgeS004G017082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 3 q11EdgeS004G017082P04LogP3 q11EdgeS004G017082P04LogP4 q11EdgeS004G017082P04LogP3_exact hBridge19
theorem q11EdgeS004G017082P04LogP5_exact : (q11EdgeS004G017082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P04LogP5 := by
  have hBridge1 : q11EdgeS004G017082P04LogP5 = N3.frac (142720845927415291766822400193387027681259681725373339210043886818539383443641947090753582645446953991755623201) (6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049) := rfl
  have hBridge2 : q11EdgeS004G017082P04LogP4 = N3.frac (13291987645199845852093982969235300835225615196447769804125788533730842990757320879135361) (4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761) := rfl
  have hBridge3 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt4 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge8 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge10 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge9.trans hBridge8
  have hInt11 : (4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13291987645199845852093982969235300835225615196447769804125788533730842990757320879135361 : Int) * (10737359207443761889441 : Int) * (6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049 : Int) = (142720845927415291766822400193387027681259681725373339210043886818539383443641947090753582645446953991755623201 : Int) * 4390446602565349226400735189964346663091462926437666610928773547742207755063031151340172268165761 * 1447528672307643366146209 := rfl
  have hBridge15 : (q11EdgeS004G017082P04LogP4 * (q11EdgeS004G017082P04LogY ^ 2)) = N3.frac (142720845927415291766822400193387027681259681725373339210043886818539383443641947090753582645446953991755623201) (6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142720845927415291766822400193387027681259681725373339210043886818539383443641947090753582645446953991755623201 : Int) * 6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049 = (142720845927415291766822400193387027681259681725373339210043886818539383443641947090753582645446953991755623201 : Int) * 6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049 := rfl
  have hBridge19 : (q11EdgeS004G017082P04LogP4 * (q11EdgeS004G017082P04LogY ^ 2)) = q11EdgeS004G017082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 4 q11EdgeS004G017082P04LogP4 q11EdgeS004G017082P04LogP5 q11EdgeS004G017082P04LogP4_exact hBridge19
theorem q11EdgeS004G017082P04LogP6_exact : (q11EdgeS004G017082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P04LogP6 := by
  have hBridge1 : q11EdgeS004G017082P04LogP6 = N3.frac (1532444989112895109016449455666224181694237576129041834748724806884086272689818817311131588765602231008766130370599834095412216520641) (9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241) := rfl
  have hBridge2 : q11EdgeS004G017082P04LogP5 = N3.frac (142720845927415291766822400193387027681259681725373339210043886818539383443641947090753582645446953991755623201) (6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049) := rfl
  have hBridge3 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hInt4 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge8 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge10 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge9.trans hBridge8
  have hInt11 : (6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142720845927415291766822400193387027681259681725373339210043886818539383443641947090753582645446953991755623201 : Int) * (10737359207443761889441 : Int) * (9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241 : Int) = (1532444989112895109016449455666224181694237576129041834748724806884086272689818817311131588765602231008766130370599834095412216520641 : Int) * 6355297341449023530606474627642653836330522863257372021913902108535471668030950304474805482810368625404056607147773750049 * 1447528672307643366146209 := rfl
  have hBridge15 : (q11EdgeS004G017082P04LogP5 * (q11EdgeS004G017082P04LogY ^ 2)) = N3.frac (1532444989112895109016449455666224181694237576129041834748724806884086272689818817311131588765602231008766130370599834095412216520641) (9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1532444989112895109016449455666224181694237576129041834748724806884086272689818817311131588765602231008766130370599834095412216520641 : Int) * 9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241 = (1532444989112895109016449455666224181694237576129041834748724806884086272689818817311131588765602231008766130370599834095412216520641 : Int) * 9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241 := rfl
  have hBridge19 : (q11EdgeS004G017082P04LogP5 * (q11EdgeS004G017082P04LogY ^ 2)) = q11EdgeS004G017082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04LogY ^ 2) 5 q11EdgeS004G017082P04LogP5 q11EdgeS004G017082P04LogP6 q11EdgeS004G017082P04LogP5_exact hBridge19
def q11EdgeS004G017082P04LogPositive : QI := ⟨((237996807039 : Rat) / 274877906944), ((475993614079 : Rat) / 549755813888)⟩
theorem q11EdgeS004G017082P04LogPositive_exact : logPos q11EdgeS004G017082P04LogArgument q11EdgeS004G017082P04LogK = q11EdgeS004G017082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082P04LogArgument q11EdgeS004G017082P04LogK q11EdgeS004G017082P04LogDown q11EdgeS004G017082P04LogUp q11EdgeS004G017082P04LogY q11EdgeS004G017082P04LogH0 q11EdgeS004G017082P04LogP6 q11EdgeS004G017082P04LogPositive
    q11EdgeS004G017082P04LogDown_exact q11EdgeS004G017082P04LogUp_exact q11EdgeS004G017082P04LogY_exact q11EdgeS004G017082P04LogH0_exact q11EdgeS004G017082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P04LogDown = N3.frac (653377043409) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G017082P04LogUp = N3.frac (1306754086819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082P04LogY = N3.frac (103621229521) (1203132857297) := rfl
  have hBridge7 : q11EdgeS004G017082P04LogH0 = N3.frac (3153685384650719108931923402567567307279593339338527525408926476972350419551590074708220404109082862031260274408448273148596) (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255) := rfl
  have hBridge8 : q11EdgeS004G017082P04LogP6 = N3.frac (1532444989112895109016449455666224181694237576129041834748724806884086272689818817311131588765602231008766130370599834095412216520641) (9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (653377043409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 653377043408 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1203132857297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203132857296 rfl
  have hInt15 : (0 : Int) * 1203132857297 ≤ (103621229521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103621229521 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G017082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103621229521 : Int) * (3153685384650719108931923402567567307279593339338527525408926476972350419551590074708220404109082862031260274408448273148596 : Int) * (3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735 : Int) = (326788757079915335204335436061445172658234675535140399028574529852565843995195961031846043599642646767348797171367261013386767454902516 : Int) * 1203132857297 * 3145872184017266647650204940683113648983608817312399150847381543725058475675320400715028713991132469575008020538148006274255 := rfl
  have hBridge21 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogH0) = N3.frac (326788757079915335204335436061445172658234675535140399028574529852565843995195961031846043599642646767348797171367261013386767454902516) (3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (326788757079915335204335436061445172658234675535140399028574529852565843995195961031846043599642646767348797171367261013386767454902516 : Int) * (3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735 : Int) = (653577514159830670408670872122890345316469351070280798057149059705131687990391922063692087199285293534697594342734522026773534909805032 : Int) * 1 * 3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogH0)) = N3.frac (653577514159830670408670872122890345316469351070280798057149059705131687990391922063692087199285293534697594342734522026773534909805032) (3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11068190790112597143559500069978785615788093036134500083282041088735327285032130618657579568016105264612233399035344376829264816664340415961416807879326066577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103621229521 : Int) * (1532444989112895109016449455666224181694237576129041834748724806884086272689818817311131588765602231008766130370599834095412216520641 : Int) * (11068190790112597143559500069978785615788093036134500083282041088735327285032130618657579568016105264612233399035344376829264816664340415961416807879326066577 : Int) = (158793833945173650272191825610085329898778998519170154672308566576202304504757109708501534427713853849149018558142934199245230701192689095042961 : Int) * 1203132857297 * 9199475122788000653938972157718165355487251833531121234039490687956166881334825896871949758949302958155593302413760915194071393273985877154914241 := rfl
  have hBridge31 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) = N3.frac (158793833945173650272191825610085329898778998519170154672308566576202304504757109708501534427713853849149018558142934199245230701192689095042961) (11068190790112597143559500069978785615788093036134500083282041088735327285032130618657579568016105264612233399035344376829264816664340415961416807879326066577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1203132857297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (103621229521 : Int) * (103621229521 : Int) * (1447528672307643366146209 : Int) = (10737359207443761889441 : Int) * 1203132857297 * 1203132857297 := rfl
  have hBridge36 : (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) = N3.frac (10737359207443761889441) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G017082P04LogY ^ 2) = (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogY) := pow_two q11EdgeS004G017082P04LogY
  have hBridge38 : (q11EdgeS004G017082P04LogY ^ 2) = N3.frac (10737359207443761889441) (1447528672307643366146209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1447528672307643366146209 - (10737359207443761889441 : Int) * 1) * (1447528672307643366146209 : Int) = (1436791313100199604256768 : Int) * 1 * 1447528672307643366146209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2)) = N3.frac (1436791313100199604256768) (1447528672307643366146209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (11068190790112597143559500069978785615788093036134500083282041088735327285032130618657579568016105264612233399035344376829264816664340415961416807879326066577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1447528672307643366146209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10986090074207259967509654744482149761646339571849290783806084438709892573318766104107961668087693712369245298472071735806790164280712481461078825507911368704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1436791313100199604256768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (158793833945173650272191825610085329898778998519170154672308566576202304504757109708501534427713853849149018558142934199245230701192689095042961 : Int) * 1447528672307643366146209 * (10986090074207259967509654744482149761646339571849290783806084438709892573318766104107961668087693712369245298472071735806790164280712481461078825507911368704 : Int) = (158793833945173650272191825610085329898778998519170154672308566576202304504757109708501534427713853849149018558142934199245230701192689095042961 : Int) * 11068190790112597143559500069978785615788093036134500083282041088735327285032130618657579568016105264612233399035344376829264816664340415961416807879326066577 * (1436791313100199604256768 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) / ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2))) = N3.frac (158793833945173650272191825610085329898778998519170154672308566576202304504757109708501534427713853849149018558142934199245230701192689095042961) (10986090074207259967509654744482149761646339571849290783806084438709892573318766104107961668087693712369245298472071735806790164280712481461078825507911368704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10986090074207259967509654744482149761646339571849290783806084438709892573318766104107961668087693712369245298472071735806790164280712481461078825507911368704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5493045037103629983754827372241074880823169785924645391903042219354946286659383052053980834043846856184622649236035867903395082140356240730539412753955684352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (158793833945173650272191825610085329898778998519170154672308566576202304504757109708501534427713853849149018558142934199245230701192689095042961 : Int) * (5493045037103629983754827372241074880823169785924645391903042219354946286659383052053980834043846856184622649236035867903395082140356240730539412753955684352 : Int) = (158793833945173650272191825610085329898778998519170154672308566576202304504757109708501534427713853849149018558142934199245230701192689095042961 : Int) * 1 * 10986090074207259967509654744482149761646339571849290783806084438709892573318766104107961668087693712369245298472071735806790164280712481461078825507911368704 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) / ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2)))) = N3.frac (158793833945173650272191825610085329898778998519170154672308566576202304504757109708501534427713853849149018558142934199245230701192689095042961) (5493045037103629983754827372241074880823169785924645391903042219354946286659383052053980834043846856184622649236035867903395082140356240730539412753955684352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G017082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G017082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G017082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G017082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1306754086819 : Int) * 549755813888 - (653377043409 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G017082P04LogUp - q11EdgeS004G017082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1306754086818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (653377043409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1306754086818 : Int) = (1 : Int) * 1099511627776 * (653377043409 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G017082P04LogUp - q11EdgeS004G017082P04LogDown) / q11EdgeS004G017082P04LogDown) = N3.frac (1) (1306754086818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5493045037103629983754827372241074880823169785924645391903042219354946286659383052053980834043846856184622649236035867903395082140356240730539412753955684352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((653577514159830670408670872122890345316469351070280798057149059705131687990391922063692087199285293534697594342734522026773534909805032 : Int) * 5493045037103629983754827372241074880823169785924645391903042219354946286659383052053980834043846856184622649236035867903395082140356240730539412753955684352 - (158793833945173650272191825610085329898778998519170154672308566576202304504757109708501534427713853849149018558142934199245230701192689095042961 : Int) * 3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735) * (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 : Int) = (156509082463718367194745994011054664637910211566885117292047230424511688408612617078647032285609659333329512709919132308019113026710016511717677028854008987531 : Int) * 3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735 * 5493045037103629983754827372241074880823169785924645391903042219354946286659383052053980834043846856184622649236035867903395082140356240730539412753955684352 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) / ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2))))) = N3.frac (156509082463718367194745994011054664637910211566885117292047230424511688408612617078647032285609659333329512709919132308019113026710016511717677028854008987531) (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G017082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((156509082463718367194745994011054664637910211566885117292047230424511688408612617078647032285609659333329512709919132308019113026710016511717677028854008987531 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080) * (86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000 : Int) = (74839087933507278508736810332258271372374590822363501812279609808877706904174821257571482730250170876491360936700979121714661323675819396242173154261525591438265767636851611 : Int) * 906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) / ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2))))) + ((q11EdgeS004G017082P04LogK : Rat) * L2.lo)) = N3.frac (74839087933507278508736810332258271372374590822363501812279609808877706904174821257571482730250170876491360936700979121714661323675819396242173154261525591438265767636851611) (86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5493045037103629983754827372241074880823169785924645391903042219354946286659383052053980834043846856184622649236035867903395082140356240730539412753955684352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((653577514159830670408670872122890345316469351070280798057149059705131687990391922063692087199285293534697594342734522026773534909805032 : Int) * 5493045037103629983754827372241074880823169785924645391903042219354946286659383052053980834043846856184622649236035867903395082140356240730539412753955684352 + (158793833945173650272191825610085329898778998519170154672308566576202304504757109708501534427713853849149018558142934199245230701192689095042961 : Int) * 3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735) * (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 : Int) = (156509082463770769159947901315644487940361539725751714361558556575553550235582763839133602131813464839690658281689351484143300194995767437849070616255373164661 : Int) * 3784902189447847797771331601271700923540229176291589670625166675472672344817655605378227498513550608840611319011754070377428301559988735 * 5493045037103629983754827372241074880823169785924645391903042219354946286659383052053980834043846856184622649236035867903395082140356240730539412753955684352 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) / ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2))))) = N3.frac (156509082463770769159947901315644487940361539725751714361558556575553550235582763839133602131813464839690658281689351484143300194995767437849070616255373164661) (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1306754086818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((156509082463770769159947901315644487940361539725751714361558556575553550235582763839133602131813464839690658281689351484143300194995767437849070616255373164661 : Int) * 1306754086818 + (1 : Int) * 906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080) * (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 : Int) = (156509082464464359821163359559442396886018425804766041011265965479881507686066141889809462010575729109197371390075967552060224217262047413605229651944052015221 : Int) * 906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 * 1306754086818 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) / ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2))))) + ((q11EdgeS004G017082P04LogUp - q11EdgeS004G017082P04LogDown) / q11EdgeS004G017082P04LogDown)) = N3.frac (156509082464464359821163359559442396886018425804766041011265965479881507686066141889809462010575729109197371390075967552060224217262047413605229651944052015221) (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G017082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((156509082464464359821163359559442396886018425804766041011265965479881507686066141889809462010575729109197371390075967552060224217262047413605229651944052015221 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080) * (86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000 : Int) = (74839087933578421909627515248211891443349680921154691108482704107244957896674890568461298619824686026509744489039967423498373131658834153407282103125814093884491792560596069 : Int) * 906352431122098947319546516419777355335823014677566489664001966193566137298798203588906837617234731270462737123945918204060188553158779720539003104402687918080 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) / ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2))))) + ((q11EdgeS004G017082P04LogUp - q11EdgeS004G017082P04LogDown) / q11EdgeS004G017082P04LogDown)) + ((q11EdgeS004G017082P04LogK : Rat) * L2.hi)) = N3.frac (74839087933578421909627515248211891443349680921154691108482704107244957896674890568461298619824686026509744489039967423498373131658834153407282103125814093884491792560596069) (86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (951987228156 : Int) * 86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000 ≤ (74839087933507278508736810332258271372374590822363501812279609808877706904174821257571482730250170876491360936700979121714661323675819396242173154261525591438265767636851611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62417189346929673108778317083455761173241679045059299337515596594934934009302279503952360431501643199136842163111629317665090039821090132285348349184275188892895654377947136 rfl
  have hInt114 : (74839087933507278508736810332258271372374590822363501812279609808877706904174821257571482730250170876491360936700979121714661323675819396242173154261525591438265767636851611 : Int) * 1099511627776 < ((951987228156 : Int)+1) * 86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24019314170421377012485808399082209878529772397427128891244356540895576826230691266779263944531637294643554977767612454420117761345327916624697570653932811107104345622052863 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) / ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2))))) + ((q11EdgeS004G017082P04LogK : Rat) * L2.lo))) = N3.frac (951987228156) 1099511627776 := root129_rdn_cert (951987228156 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((951987228158 : Int)-1) * 86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000 < (74839087933578421909627515248211891443349680921154691108482704107244957896674890568461298619824686026509744489039967423498373131658834153407282103125814093884491792560596069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54203682348438113395764267158603756191631420597784899394556401273207198983053380460245356698154098661902764865463281824256389249092971641533500270077401760813110943016812543 rfl
  have hInt118 : (74839087933578421909627515248211891443349680921154691108482704107244957896674890568461298619824686026509744489039967423498373131658834153407282103125814093884491792560596069 : Int) * 1099511627776 ≤ (951987228158 : Int) * 86436503517351050121264125482537971051771451442486428228759953135830510835532970770731624376033280493780397140879241772085207801166418048910045919838208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32232821168912936725499858323934214860140030844701528834203551862623311852479590310486267677879181831877632275415959947828818552073446407376545649760806239186889056983187456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) / ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2))))) + ((q11EdgeS004G017082P04LogUp - q11EdgeS004G017082P04LogDown) / q11EdgeS004G017082P04LogDown)) + ((q11EdgeS004G017082P04LogK : Rat) * L2.hi))) = N3.frac (951987228158) 1099511627776 := root129_rup_cert (951987228158 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G017082P04LogPositive.lo = N3.frac (237996807039) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G017082P04LogPositive.hi = N3.frac (475993614079) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (951987228156 : Int) * 274877906944 = (237996807039 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) / ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2))))) + ((q11EdgeS004G017082P04LogK : Rat) * L2.lo))) = q11EdgeS004G017082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (951987228158 : Int) * 549755813888 = (475993614079 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G017082P04LogY * q11EdgeS004G017082P04LogP6) / ((1 : Rat) - (q11EdgeS004G017082P04LogY ^ 2))))) + ((q11EdgeS004G017082P04LogUp - q11EdgeS004G017082P04LogDown) / q11EdgeS004G017082P04LogDown)) + ((q11EdgeS004G017082P04LogK : Rat) * L2.hi))) = q11EdgeS004G017082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G017082P04LogValue : QI := ⟨((237996807039 : Rat) / 274877906944), ((475993614079 : Rat) / 549755813888)⟩
theorem q11EdgeS004G017082P04LogValue_exact : logI q11EdgeS004G017082P04LogArgument = q11EdgeS004G017082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082P04LogArgument q11EdgeS004G017082P04LogK q11EdgeS004G017082P04LogPositive q11EdgeS004G017082P04LogValue q11EdgeS004G017082P04LogK_exact q11EdgeS004G017082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P04LogArgument = N3.frac (299340542213107262278380937086802700553721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (299340542213107262278380937086802700553721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299340542213107262278380937086802700553720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P04LogPositive.lo = N3.frac (237996807039) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G017082P04LogPositive.hi = N3.frac (475993614079) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G017082P04LogValue.lo = N3.frac (237996807039) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G017082P04LogValue.hi = N3.frac (475993614079) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (237996807039 : Int) * 274877906944 = (237996807039 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G017082P04LogPositive.lo = q11EdgeS004G017082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (475993614079 : Int) * 549755813888 = (475993614079 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G017082P04LogPositive.hi = q11EdgeS004G017082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082P04AtanMagnitude : Rat := ((479482447708794868811 : Rat) / 263509249462500000000)
def q11EdgeS004G017082P04AtanReduced : Rat := ((263509249462500000000 : Rat) / 479482447708794868811)
def q11EdgeS004G017082P04AtanRatio : Rat := ((47536051216205131189 : Rat) / 1222474144880089737622)
def q11EdgeS004G017082P04AtanDown : Rat := ((42754639245 : Rat) / 1099511627776)
def q11EdgeS004G017082P04AtanUp : Rat := ((21377319623 : Rat) / 549755813888)
def q11EdgeS004G017082P04AtanIndex : Nat := 2
theorem q11EdgeS004G017082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082P04AtanArgument = q11EdgeS004G017082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082P04AtanArgument = N3.frac (479482447708794868811) (263509249462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (0 : Int) * 263509249462500000000 ≤ (479482447708794868811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479482447708794868811 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082P04AtanMagnitude = N3.frac (479482447708794868811) (263509249462500000000) := rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (479482447708794868811 : Int) * 263509249462500000000 = (479482447708794868811 : Int) * 263509249462500000000 := rfl
  have hBridge11 : q11EdgeS004G017082P04AtanArgument = q11EdgeS004G017082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082P04AtanMagnitude = q11EdgeS004G017082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G017082P04AtanMagnitude = N3.frac (479482447708794868811) (263509249462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (1 : Int) * 263509249462500000000 < (479482447708794868811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215973198246294868810 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (479482447708794868811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (479482447708794868811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263509249462500000000 * (479482447708794868811 : Int) = (263509249462500000000 : Int) * 1 * (479482447708794868811 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082P04AtanMagnitude) = N3.frac (263509249462500000000) (479482447708794868811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082P04AtanReduced = N3.frac (263509249462500000000) (479482447708794868811) := rfl
  have hInt14 : (479482447708794868811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (479482447708794868811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263509249462500000000 : Int) * 479482447708794868811 = (263509249462500000000 : Int) * 479482447708794868811 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082P04AtanMagnitude) = q11EdgeS004G017082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082P04AtanIndex_exact : atIdx q11EdgeS004G017082P04AtanReduced = q11EdgeS004G017082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G017082P04AtanReduced = N3.frac (263509249462500000000) (479482447708794868811) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (479482447708794868811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479482447708794868810 rfl
  have hInt12 : (1 : Int) * 479482447708794868811 ≤ (263509249462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1628591547991205131189 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (479482447708794868811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479482447708794868810 rfl
  have hInt24 : (3 : Int) * 479482447708794868811 ≤ (263509249462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 669626652573615393567 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (479482447708794868811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479482447708794868810 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (263509249462500000000 : Int) * 8 < (5 : Int) * 479482447708794868811 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289338242843974344054 rfl
  have hBridge37 : q11EdgeS004G017082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G017082P04AtanIndex]
theorem q11EdgeS004G017082P04AtanRatio_exact : (q11EdgeS004G017082P04AtanReduced - (q11EdgeS004G017082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082P04AtanReduced * ((q11EdgeS004G017082P04AtanIndex : Rat) / 4)) = q11EdgeS004G017082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G017082P04AtanReduced = N3.frac (263509249462500000000) (479482447708794868811) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G017082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G017082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G017082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (479482447708794868811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (958964895417589737622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263509249462500000000 : Int) * 2 - (1 : Int) * 479482447708794868811) * (958964895417589737622 : Int) = (47536051216205131189 : Int) * 479482447708794868811 * 2 := rfl
  have hBridge16 : (q11EdgeS004G017082P04AtanReduced - ((q11EdgeS004G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (47536051216205131189) (958964895417589737622) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (479482447708794868811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (479482447708794868811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263509249462500000000 : Int) * (1 : Int) * (479482447708794868811 : Int) = (131754624731250000000 : Int) * 479482447708794868811 * 2 := rfl
  have hBridge22 : (q11EdgeS004G017082P04AtanReduced * ((q11EdgeS004G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (131754624731250000000) (479482447708794868811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479482447708794868811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (479482447708794868811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 479482447708794868811 + (131754624731250000000 : Int) * 1) * (479482447708794868811 : Int) = (611237072440044868811 : Int) * 1 * 479482447708794868811 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082P04AtanReduced * ((q11EdgeS004G017082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (611237072440044868811) (479482447708794868811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958964895417589737622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (479482447708794868811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1222474144880089737622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (611237072440044868811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (47536051216205131189 : Int) * 479482447708794868811 * (1222474144880089737622 : Int) = (47536051216205131189 : Int) * 958964895417589737622 * (611237072440044868811 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P04AtanReduced - ((q11EdgeS004G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P04AtanReduced * ((q11EdgeS004G017082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (47536051216205131189) (1222474144880089737622) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082P04AtanRatio = N3.frac (47536051216205131189) (1222474144880089737622) := rfl
  have hInt35 : (1222474144880089737622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1222474144880089737622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (47536051216205131189 : Int) * 1222474144880089737622 = (47536051216205131189 : Int) * 1222474144880089737622 := rfl
  have hBridge38 : ((q11EdgeS004G017082P04AtanReduced - ((q11EdgeS004G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P04AtanReduced * ((q11EdgeS004G017082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082P04AtanDown_exact : rdn q11EdgeS004G017082P04AtanRatio = q11EdgeS004G017082P04AtanDown := by
  have hBridge1 : q11EdgeS004G017082P04AtanRatio = N3.frac (47536051216205131189) (1222474144880089737622) := rfl
  have hInt2 : 0 < (1222474144880089737622 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42754639245 : Int) * 1222474144880089737622 ≤ (47536051216205131189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84907787885702130274 rfl
  have hInt4 : (47536051216205131189 : Int) * 1099511627776 < ((42754639245 : Int)+1) * 1222474144880089737622 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1137566356994387607347 rfl
  have hBridge5 : (rdn q11EdgeS004G017082P04AtanRatio) = N3.frac (42754639245) 1099511627776 := root129_rdn_cert (42754639245 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42754639245 : Int) * 1099511627776 = (42754639245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082P04AtanRatio) = q11EdgeS004G017082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082P04AtanUp_exact : rup q11EdgeS004G017082P04AtanRatio = q11EdgeS004G017082P04AtanUp := by
  have hBridge1 : q11EdgeS004G017082P04AtanRatio = N3.frac (47536051216205131189) (1222474144880089737622) := rfl
  have hInt2 : 0 < (1222474144880089737622 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42754639246 : Int)-1) * 1222474144880089737622 < (47536051216205131189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84907787885702130273 rfl
  have hInt4 : (47536051216205131189 : Int) * 1099511627776 ≤ (42754639246 : Int) * 1222474144880089737622 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1137566356994387607348 rfl
  have hBridge5 : (rup q11EdgeS004G017082P04AtanRatio) = N3.frac (42754639246) 1099511627776 := root129_rup_cert (42754639246 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P04AtanUp = N3.frac (21377319623) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42754639246 : Int) * 549755813888 = (21377319623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082P04AtanRatio) = q11EdgeS004G017082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082P04AtanH0 : Rat := ((198733116007521787658500306731595491294248246597389624530473987586042003362764057151872617257333045660123485048652239374977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G017082P04AtanH1 : Rat := ((164321949469572546859128307509006202964220905393242380852895529361890933949275407885876338328854197 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G017082P04AtanH2 : Rat := ((135900460483832069486834131592886267550391259642088321355716162177203133877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G017082P04AtanH3 : Rat := ((16057634760398697410790331983256430274025290673911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G017082P04AtanH4 : Rat := ((13281732383168190074237711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G017082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P04AtanP1 : Rat := ((1827959176970094170025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G017082P04AtanP2 : Rat := ((3341434752669184056303688497516493608500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G017082P04AtanP3 : Rat := ((6108006320388431861236531292174817265348471211371631094068765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G017082P04AtanP4 : Rat := ((11165186206345371226882746123979613010409234920632873976688088107243246889260625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G017082P04AtanP5 : Rat := ((20409504588468932805325884942250300808441332921664132148865195373677417245957626820115002599230800791015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G017082P04AtanP6 : Rat := ((37307741209905030926795071605786776704251503390398320926141206489111685170365956668315805652905936269316591474901416211181640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G017082P04AtanH6_exact : hsum (-q11EdgeS004G017082P04AtanDown ^ 2) 6 0 = q11EdgeS004G017082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge8 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (-1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082P04AtanH5_exact : hsum (-q11EdgeS004G017082P04AtanDown ^ 2) 5 1 = q11EdgeS004G017082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge8 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (-1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1827959176970094170025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH6)) = q11EdgeS004G017082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P04AtanDown ^ 2) 5 0 q11EdgeS004G017082P04AtanH6 q11EdgeS004G017082P04AtanH5 q11EdgeS004G017082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_52b0fe885328e566 : q11EdgeS004G017082P04AtanH4 = N3.frac (13281732383168190074237711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanH4_exact : hsum (-q11EdgeS004G017082P04AtanDown ^ 2) 4 2 = q11EdgeS004G017082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge8 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (-1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P04AtanH4 = N3.frac (13281732383168190074237711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52b0fe885328e566
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1827959176970094170025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1827959176970094170025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH5) = N3.frac (-1827959176970094170025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1827959176970094170025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281732383168190074237711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH5)) = N3.frac (13281732383168190074237711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281732383168190074237711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281732383168190074237711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH5)) = q11EdgeS004G017082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P04AtanDown ^ 2) 4 1 q11EdgeS004G017082P04AtanH5 q11EdgeS004G017082P04AtanH4 q11EdgeS004G017082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5dde71af9afd58c5 : q11EdgeS004G017082P04AtanH3 = N3.frac (16057634760398697410790331983256430274025290673911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanH3_exact : hsum (-q11EdgeS004G017082P04AtanDown ^ 2) 3 3 = q11EdgeS004G017082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge8 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (-1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P04AtanH3 = N3.frac (16057634760398697410790331983256430274025290673911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5dde71af9afd58c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P04AtanH4 = N3.frac (13281732383168190074237711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52b0fe885328e566
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1827959176970094170025 : Int) * (13281732383168190074237711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2697607177319241350028739517526134598566756975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH4) = N3.frac (-2697607177319241350028739517526134598566756975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2697607177319241350028739517526134598566756975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16057634760398697410790331983256430274025290673911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH4)) = N3.frac (16057634760398697410790331983256430274025290673911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16057634760398697410790331983256430274025290673911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16057634760398697410790331983256430274025290673911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH4)) = q11EdgeS004G017082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P04AtanDown ^ 2) 3 2 q11EdgeS004G017082P04AtanH4 q11EdgeS004G017082P04AtanH3 q11EdgeS004G017082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3c6333e78b396e45 : q11EdgeS004G017082P04AtanH2 = N3.frac (135900460483832069486834131592886267550391259642088321355716162177203133877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanH2_exact : hsum (-q11EdgeS004G017082P04AtanDown ^ 2) 2 4 = q11EdgeS004G017082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge8 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (-1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P04AtanH2 = N3.frac (135900460483832069486834131592886267550391259642088321355716162177203133877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c6333e78b396e45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P04AtanH3 = N3.frac (16057634760398697410790331983256430274025290673911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5dde71af9afd58c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1827959176970094170025 : Int) * (16057634760398697410790331983256430274025290673911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-29352700820704778215955192863691633665000083466867683929503064465717775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH3) = N3.frac (-29352700820704778215955192863691633665000083466867683929503064465717775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-29352700820704778215955192863691633665000083466867683929503064465717775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135900460483832069486834131592886267550391259642088321355716162177203133877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH3)) = N3.frac (135900460483832069486834131592886267550391259642088321355716162177203133877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135900460483832069486834131592886267550391259642088321355716162177203133877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135900460483832069486834131592886267550391259642088321355716162177203133877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH3)) = q11EdgeS004G017082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P04AtanDown ^ 2) 2 3 q11EdgeS004G017082P04AtanH3 q11EdgeS004G017082P04AtanH2 q11EdgeS004G017082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c0f4fc998930c68a : q11EdgeS004G017082P04AtanH1 = N3.frac (164321949469572546859128307509006202964220905393242380852895529361890933949275407885876338328854197) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanH1_exact : hsum (-q11EdgeS004G017082P04AtanDown ^ 2) 1 5 = q11EdgeS004G017082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge8 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (-1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P04AtanH1 = N3.frac (164321949469572546859128307509006202964220905393242380852895529361890933949275407885876338328854197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0f4fc998930c68a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P04AtanH2 = N3.frac (135900460483832069486834131592886267550391259642088321355716162177203133877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c6333e78b396e45
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1827959176970094170025 : Int) * (135900460483832069486834131592886267550391259642088321355716162177203133877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-49684098779176495096121288683103286729114276073294144342224813473328311944638155297247455087385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH2) = N3.frac (-49684098779176495096121288683103286729114276073294144342224813473328311944638155297247455087385) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-49684098779176495096121288683103286729114276073294144342224813473328311944638155297247455087385 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164321949469572546859128307509006202964220905393242380852895529361890933949275407885876338328854197 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH2)) = N3.frac (164321949469572546859128307509006202964220905393242380852895529361890933949275407885876338328854197) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164321949469572546859128307509006202964220905393242380852895529361890933949275407885876338328854197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164321949469572546859128307509006202964220905393242380852895529361890933949275407885876338328854197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH2)) = q11EdgeS004G017082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P04AtanDown ^ 2) 1 4 q11EdgeS004G017082P04AtanH2 q11EdgeS004G017082P04AtanH1 q11EdgeS004G017082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2158d0321702f960 : q11EdgeS004G017082P04AtanH0 = N3.frac (198733116007521787658500306731595491294248246597389624530473987586042003362764057151872617257333045660123485048652239374977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanH0_exact : hsum (-q11EdgeS004G017082P04AtanDown ^ 2) 0 6 = q11EdgeS004G017082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge8 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (-1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P04AtanH0 = N3.frac (198733116007521787658500306731595491294248246597389624530473987586042003362764057151872617257333045660123485048652239374977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2158d0321702f960
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P04AtanH1 = N3.frac (164321949469572546859128307509006202964220905393242380852895529361890933949275407885876338328854197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0f4fc998930c68a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1827959176970094170025 : Int) * (164321949469572546859128307509006202964220905393242380852895529361890933949275407885876338328854197 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-100124605170173745005469512636423029139099450460585957486782867587863532532714834610074945237567360441059193249317614975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH1) = N3.frac (-100124605170173745005469512636423029139099450460585957486782867587863532532714834610074945237567360441059193249317614975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-100124605170173745005469512636423029139099450460585957486782867587863532532714834610074945237567360441059193249317614975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198733116007521787658500306731595491294248246597389624530473987586042003362764057151872617257333045660123485048652239374977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH1)) = N3.frac (198733116007521787658500306731595491294248246597389624530473987586042003362764057151872617257333045660123485048652239374977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198733116007521787658500306731595491294248246597389624530473987586042003362764057151872617257333045660123485048652239374977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198733116007521787658500306731595491294248246597389624530473987586042003362764057151872617257333045660123485048652239374977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P04AtanDown ^ 2)) * q11EdgeS004G017082P04AtanH1)) = q11EdgeS004G017082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P04AtanDown ^ 2) 0 5 q11EdgeS004G017082P04AtanH1 q11EdgeS004G017082P04AtanH0 q11EdgeS004G017082P04AtanH1_exact hBridge33
theorem q11EdgeS004G017082P04AtanP0_exact : (q11EdgeS004G017082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G017082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a8b28780af1b6e69 : q11EdgeS004G017082P04AtanP1 = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanP1_exact : (q11EdgeS004G017082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G017082P04AtanP1 = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8b28780af1b6e69
  have hBridge2 : q11EdgeS004G017082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge10 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1827959176970094170025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P04AtanP0 * (q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1827959176970094170025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1827959176970094170025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P04AtanP0 * (q11EdgeS004G017082P04AtanDown ^ 2)) = q11EdgeS004G017082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04AtanDown ^ 2) 0 q11EdgeS004G017082P04AtanP0 q11EdgeS004G017082P04AtanP1 q11EdgeS004G017082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f1cde85835e726e0 : q11EdgeS004G017082P04AtanP2 = N3.frac (3341434752669184056303688497516493608500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanP2_exact : (q11EdgeS004G017082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G017082P04AtanP2 = N3.frac (3341434752669184056303688497516493608500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1cde85835e726e0
  have hBridge2 : q11EdgeS004G017082P04AtanP1 = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8b28780af1b6e69
  have hBridge3 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge10 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1827959176970094170025 : Int) * (1827959176970094170025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3341434752669184056303688497516493608500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P04AtanP1 * (q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (3341434752669184056303688497516493608500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3341434752669184056303688497516493608500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3341434752669184056303688497516493608500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P04AtanP1 * (q11EdgeS004G017082P04AtanDown ^ 2)) = q11EdgeS004G017082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04AtanDown ^ 2) 1 q11EdgeS004G017082P04AtanP1 q11EdgeS004G017082P04AtanP2 q11EdgeS004G017082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d5180442cba02339 : q11EdgeS004G017082P04AtanP3 = N3.frac (6108006320388431861236531292174817265348471211371631094068765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanP3_exact : (q11EdgeS004G017082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G017082P04AtanP3 = N3.frac (6108006320388431861236531292174817265348471211371631094068765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5180442cba02339
  have hBridge2 : q11EdgeS004G017082P04AtanP2 = N3.frac (3341434752669184056303688497516493608500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f1cde85835e726e0
  have hBridge3 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge10 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3341434752669184056303688497516493608500625 : Int) * (1827959176970094170025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6108006320388431861236531292174817265348471211371631094068765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P04AtanP2 * (q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (6108006320388431861236531292174817265348471211371631094068765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6108006320388431861236531292174817265348471211371631094068765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6108006320388431861236531292174817265348471211371631094068765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P04AtanP2 * (q11EdgeS004G017082P04AtanDown ^ 2)) = q11EdgeS004G017082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04AtanDown ^ 2) 2 q11EdgeS004G017082P04AtanP2 q11EdgeS004G017082P04AtanP3 q11EdgeS004G017082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cab2b6c96d91fcb6 : q11EdgeS004G017082P04AtanP4 = N3.frac (11165186206345371226882746123979613010409234920632873976688088107243246889260625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanP4_exact : (q11EdgeS004G017082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G017082P04AtanP4 = N3.frac (11165186206345371226882746123979613010409234920632873976688088107243246889260625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cab2b6c96d91fcb6
  have hBridge2 : q11EdgeS004G017082P04AtanP3 = N3.frac (6108006320388431861236531292174817265348471211371631094068765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5180442cba02339
  have hBridge3 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge10 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6108006320388431861236531292174817265348471211371631094068765625 : Int) * (1827959176970094170025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11165186206345371226882746123979613010409234920632873976688088107243246889260625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P04AtanP3 * (q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (11165186206345371226882746123979613010409234920632873976688088107243246889260625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11165186206345371226882746123979613010409234920632873976688088107243246889260625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11165186206345371226882746123979613010409234920632873976688088107243246889260625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P04AtanP3 * (q11EdgeS004G017082P04AtanDown ^ 2)) = q11EdgeS004G017082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04AtanDown ^ 2) 3 q11EdgeS004G017082P04AtanP3 q11EdgeS004G017082P04AtanP4 q11EdgeS004G017082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_478a8c36039e8b47 : q11EdgeS004G017082P04AtanP5 = N3.frac (20409504588468932805325884942250300808441332921664132148865195373677417245957626820115002599230800791015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanP5_exact : (q11EdgeS004G017082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G017082P04AtanP5 = N3.frac (20409504588468932805325884942250300808441332921664132148865195373677417245957626820115002599230800791015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_478a8c36039e8b47
  have hBridge2 : q11EdgeS004G017082P04AtanP4 = N3.frac (11165186206345371226882746123979613010409234920632873976688088107243246889260625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cab2b6c96d91fcb6
  have hBridge3 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge10 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11165186206345371226882746123979613010409234920632873976688088107243246889260625390625 : Int) * (1827959176970094170025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (20409504588468932805325884942250300808441332921664132148865195373677417245957626820115002599230800791015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P04AtanP4 * (q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (20409504588468932805325884942250300808441332921664132148865195373677417245957626820115002599230800791015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20409504588468932805325884942250300808441332921664132148865195373677417245957626820115002599230800791015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (20409504588468932805325884942250300808441332921664132148865195373677417245957626820115002599230800791015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P04AtanP4 * (q11EdgeS004G017082P04AtanDown ^ 2)) = q11EdgeS004G017082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04AtanDown ^ 2) 4 q11EdgeS004G017082P04AtanP4 q11EdgeS004G017082P04AtanP5 q11EdgeS004G017082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b316753b2d4455f4 : q11EdgeS004G017082P04AtanP6 = N3.frac (37307741209905030926795071605786776704251503390398320926141206489111685170365956668315805652905936269316591474901416211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanP6_exact : (q11EdgeS004G017082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G017082P04AtanP6 = N3.frac (37307741209905030926795071605786776704251503390398320926141206489111685170365956668315805652905936269316591474901416211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b316753b2d4455f4
  have hBridge2 : q11EdgeS004G017082P04AtanP5 = N3.frac (20409504588468932805325884942250300808441332921664132148865195373677417245957626820115002599230800791015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_478a8c36039e8b47
  have hBridge3 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42754639245 : Int) * (42754639245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1827959176970094170025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P04AtanDown ^ 2) = (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanDown) := pow_two q11EdgeS004G017082P04AtanDown
  have hBridge10 : (q11EdgeS004G017082P04AtanDown ^ 2) = N3.frac (1827959176970094170025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20409504588468932805325884942250300808441332921664132148865195373677417245957626820115002599230800791015625 : Int) * (1827959176970094170025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (37307741209905030926795071605786776704251503390398320926141206489111685170365956668315805652905936269316591474901416211181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P04AtanP5 * (q11EdgeS004G017082P04AtanDown ^ 2)) = N3.frac (37307741209905030926795071605786776704251503390398320926141206489111685170365956668315805652905936269316591474901416211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37307741209905030926795071605786776704251503390398320926141206489111685170365956668315805652905936269316591474901416211181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (37307741209905030926795071605786776704251503390398320926141206489111685170365956668315805652905936269316591474901416211181640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P04AtanP5 * (q11EdgeS004G017082P04AtanDown ^ 2)) = q11EdgeS004G017082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P04AtanDown ^ 2) 5 q11EdgeS004G017082P04AtanP5 q11EdgeS004G017082P04AtanP6 q11EdgeS004G017082P04AtanP5_exact hBridge19
def q11EdgeS004G017082P04AtanSeries : QI := ⟨((133535425245585286703371984357182221976785547704046460041901653070936975015980136868944243288351058084873197052526189749541434565624007755480526108378938075495 : Rat) / (1001 * 2 ^ 520)), ((133535425248710157247880461117992851173604965920701706609482324314574680772403976278640389149935462159443988948572025139087135400320039574630023815693679072921 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G017082P04AtanShifted : QI := ⟨((823283366896259809927152988591721740882532076533068213113643283949110563341635905223320055785417966197959659591695324461821234902948431017736853757090893715760139474830025107 : Rat) / (477313995361328125 * 2 ^ 520)), ((164656673379549972863797478897172206086583306210715537370732046492748694061933917072478734193360880811371004965614311836249271779798085784369082984228065597100067264659732809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G017082P04AtanPositive : QI := ⟨((350040503919572181135601823944281092956292978543327275026774227433309464919948341874379175755525504777221813389893534706200266341529294113566556393074488717199597618276845239 : Rat) / (95462799072265625 * 2 ^ 520)), ((1750202519599350960078035185611804849361557354453456915752310232401403001203457326159630068784516659818599815591889483403696549630717687549641909313927956051854139580145278573 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G017082P04AtanValue : QI := ⟨((1174589779201 : Rat) / 1099511627776), ((1174589779203 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cb8029d337d286ca : q11EdgeS004G017082P04AtanSeries.lo = N3.frac (133535425245585286703371984357182221976785547704046460041901653070936975015980136868944243288351058084873197052526189749541434565624007755480526108378938075495) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d5106acedcb5c03 : q11EdgeS004G017082P04AtanSeries.hi = N3.frac (133535425248710157247880461117992851173604965920701706609482324314574680772403976278640389149935462159443988948572025139087135400320039574630023815693679072921) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanSeries_exact : atser q11EdgeS004G017082P04AtanRatio = q11EdgeS004G017082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082P04AtanRatio q11EdgeS004G017082P04AtanDown q11EdgeS004G017082P04AtanUp q11EdgeS004G017082P04AtanH0 q11EdgeS004G017082P04AtanP6 q11EdgeS004G017082P04AtanSeries
    q11EdgeS004G017082P04AtanDown_exact q11EdgeS004G017082P04AtanUp_exact q11EdgeS004G017082P04AtanH0_exact q11EdgeS004G017082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P04AtanDown = N3.frac (42754639245) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082P04AtanUp = N3.frac (21377319623) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G017082P04AtanH0 = N3.frac (198733116007521787658500306731595491294248246597389624530473987586042003362764057151872617257333045660123485048652239374977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2158d0321702f960
  have hBridge7 : q11EdgeS004G017082P04AtanP6 = N3.frac (37307741209905030926795071605786776704251503390398320926141206489111685170365956668315805652905936269316591474901416211181640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b316753b2d4455f4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42754639245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42754639245 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G017082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (42754639245 : Int) * (198733116007521787658500306731595491294248246597389624530473987586042003362764057151872617257333045660123485048652239374977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (8496762680936328737816673872031210273554121926745192155506417848097834251192054129580875927031235698015692485407277767938525915172365 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanH0) = N3.frac (8496762680936328737816673872031210273554121926745192155506417848097834251192054129580875927031235698015692485407277767938525915172365) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42754639245 : Int) * (37307741209905030926795071605786776704251503390398320926141206489111685170365956668315805652905936269316591474901416211181640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1595079016475309417985691290549356492381643085205374608050901573371023119973012841983144392421524991113592031202452522048665780089111328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanP6) = N3.frac (1595079016475309417985691290549356492381643085205374608050901573371023119973012841983144392421524991113592031202452522048665780089111328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1595079016475309417985691290549356492381643085205374608050901573371023119973012841983144392421524991113592031202452522048665780089111328125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1595079016475309417985691290549356492381643085205374608050901573371023119973012841983144392421524991113592031202452522048665780089111328125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanP6) / (13 : Rat)) = N3.frac (1595079016475309417985691290549356492381643085205374608050901573371023119973012841983144392421524991113592031202452522048665780089111328125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((8496762680936328737816673872031210273554121926745192155506417848097834251192054129580875927031235698015692485407277767938525915172365 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1595079016475309417985691290549356492381643085205374608050901573371023119973012841983144392421524991113592031202452522048665780089111328125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (133535425245585286703371984357182221976785547704046460041901653070936975015980136868944243288351058084873197052526189749541434565624007755480526108378938075495 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanH0) - ((q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanP6) / (13 : Rat))) = N3.frac (133535425245585286703371984357182221976785547704046460041901653070936975015980136868944243288351058084873197052526189749541434565624007755480526108378938075495) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((8496762680936328737816673872031210273554121926745192155506417848097834251192054129580875927031235698015692485407277767938525915172365 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1595079016475309417985691290549356492381643085205374608050901573371023119973012841983144392421524991113592031202452522048665780089111328125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (133535425245585286949014152894379872346582006448647359868674688192564664655818979168081803764195035750277433485441038381034607370801696150975056242102082606745 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanH0) + ((q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanP6) / (13 : Rat))) = N3.frac (133535425245585286949014152894379872346582006448647359868674688192564664655818979168081803764195035750277433485441038381034607370801696150975056242102082606745) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21377319623 : Int) * 1099511627776 - (42754639245 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G017082P04AtanUp - q11EdgeS004G017082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((133535425245585286949014152894379872346582006448647359868674688192564664655818979168081803764195035750277433485441038381034607370801696150975056242102082606745 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (133535425248710157247880461117992851173604965920701706609482324314574680772403976278640389149935462159443988948572025139087135400320039574630023815693679072921 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanH0) + ((q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P04AtanUp - q11EdgeS004G017082P04AtanDown)) = N3.frac (133535425248710157247880461117992851173604965920701706609482324314574680772403976278640389149935462159443988948572025139087135400320039574630023815693679072921) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G017082P04AtanSeries.lo = N3.frac (133535425245585286703371984357182221976785547704046460041901653070936975015980136868944243288351058084873197052526189749541434565624007755480526108378938075495) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb8029d337d286ca
  have hBridge52 : q11EdgeS004G017082P04AtanSeries.hi = N3.frac (133535425248710157247880461117992851173604965920701706609482324314574680772403976278640389149935462159443988948572025139087135400320039574630023815693679072921) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d5106acedcb5c03
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (133535425245585286703371984357182221976785547704046460041901653070936975015980136868944243288351058084873197052526189749541434565624007755480526108378938075495 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (133535425245585286703371984357182221976785547704046460041901653070936975015980136868944243288351058084873197052526189749541434565624007755480526108378938075495 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanH0) - ((q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanP6) / (13 : Rat))) = q11EdgeS004G017082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (133535425248710157247880461117992851173604965920701706609482324314574680772403976278640389149935462159443988948572025139087135400320039574630023815693679072921 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (133535425248710157247880461117992851173604965920701706609482324314574680772403976278640389149935462159443988948572025139087135400320039574630023815693679072921 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanH0) + ((q11EdgeS004G017082P04AtanDown * q11EdgeS004G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P04AtanUp - q11EdgeS004G017082P04AtanDown)) = q11EdgeS004G017082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_04fc37a43219913a : q11EdgeS004G017082P04AtanShifted.lo = N3.frac (823283366896259809927152988591721740882532076533068213113643283949110563341635905223320055785417966197959659591695324461821234902948431017736853757090893715760139474830025107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae21ddd0efcecbec : q11EdgeS004G017082P04AtanShifted.hi = N3.frac (164656673379549972863797478897172206086583306210715537370732046492748694061933917072478734193360880811371004965614311836249271779798085784369082984228065597100067264659732809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanShifted_exact : atanS q11EdgeS004G017082P04AtanReduced = q11EdgeS004G017082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082P04AtanReduced q11EdgeS004G017082P04AtanRatio q11EdgeS004G017082P04AtanIndex q11EdgeS004G017082P04AtanSeries q11EdgeS004G017082P04AtanShifted
    q11EdgeS004G017082P04AtanIndex_exact q11EdgeS004G017082P04AtanRatio_exact q11EdgeS004G017082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082P04AtanSeries.lo = N3.frac (133535425245585286703371984357182221976785547704046460041901653070936975015980136868944243288351058084873197052526189749541434565624007755480526108378938075495) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb8029d337d286ca
  have hBridge9 : q11EdgeS004G017082P04AtanSeries.hi = N3.frac (133535425248710157247880461117992851173604965920701706609482324314574680772403976278640389149935462159443988948572025139087135400320039574630023815693679072921) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d5106acedcb5c03
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (133535425245585286703371984357182221976785547704046460041901653070936975015980136868944243288351058084873197052526189749541434565624007755480526108378938075495 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (823283366896259809927152988591721740882532076533068213113643283949110563341635905223320055785417966197959659591695324461821234902948431017736853757090893715760139474830025107 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G017082P04AtanSeries.lo) = N3.frac (823283366896259809927152988591721740882532076533068213113643283949110563341635905223320055785417966197959659591695324461821234902948431017736853757090893715760139474830025107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (133535425248710157247880461117992851173604965920701706609482324314574680772403976278640389149935462159443988948572025139087135400320039574630023815693679072921 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (164656673379549972863797478897172206086583306210715537370732046492748694061933917072478734193360880811371004965614311836249271779798085784369082984228065597100067264659732809 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G017082P04AtanSeries.hi) = N3.frac (164656673379549972863797478897172206086583306210715537370732046492748694061933917072478734193360880811371004965614311836249271779798085784369082984228065597100067264659732809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082P04AtanShifted.lo = N3.frac (823283366896259809927152988591721740882532076533068213113643283949110563341635905223320055785417966197959659591695324461821234902948431017736853757090893715760139474830025107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04fc37a43219913a
  have hBridge21 : q11EdgeS004G017082P04AtanShifted.hi = N3.frac (164656673379549972863797478897172206086583306210715537370732046492748694061933917072478734193360880811371004965614311836249271779798085784369082984228065597100067264659732809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae21ddd0efcecbec
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (823283366896259809927152988591721740882532076533068213113643283949110563341635905223320055785417966197959659591695324461821234902948431017736853757090893715760139474830025107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (823283366896259809927152988591721740882532076533068213113643283949110563341635905223320055785417966197959659591695324461821234902948431017736853757090893715760139474830025107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G017082P04AtanSeries.lo) = q11EdgeS004G017082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (164656673379549972863797478897172206086583306210715537370732046492748694061933917072478734193360880811371004965614311836249271779798085784369082984228065597100067264659732809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (164656673379549972863797478897172206086583306210715537370732046492748694061933917072478734193360880811371004965614311836249271779798085784369082984228065597100067264659732809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G017082P04AtanSeries.hi) = q11EdgeS004G017082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_18ee3ceeb5297f97 : q11EdgeS004G017082P04AtanPositive.lo = N3.frac (350040503919572181135601823944281092956292978543327275026774227433309464919948341874379175755525504777221813389893534706200266341529294113566556393074488717199597618276845239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47a313bd651cd6c0 : q11EdgeS004G017082P04AtanPositive.hi = N3.frac (1750202519599350960078035185611804849361557354453456915752310232401403001203457326159630068784516659818599815591889483403696549630717687549641909313927956051854139580145278573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P04AtanPositive_exact : atanP q11EdgeS004G017082P04AtanMagnitude = q11EdgeS004G017082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082P04AtanMagnitude q11EdgeS004G017082P04AtanReduced q11EdgeS004G017082P04AtanShifted q11EdgeS004G017082P04AtanPositive
    q11EdgeS004G017082P04AtanReduced_exact q11EdgeS004G017082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P04AtanMagnitude = N3.frac (479482447708794868811) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (1 : Int) * 263509249462500000000 < (479482447708794868811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215973198246294868810 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082P04AtanShifted.lo = N3.frac (823283366896259809927152988591721740882532076533068213113643283949110563341635905223320055785417966197959659591695324461821234902948431017736853757090893715760139474830025107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04fc37a43219913a
  have hBridge24 : q11EdgeS004G017082P04AtanShifted.hi = N3.frac (164656673379549972863797478897172206086583306210715537370732046492748694061933917072478734193360880811371004965614311836249271779798085784369082984228065597100067264659732809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae21ddd0efcecbec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (164656673379549972863797478897172206086583306210715537370732046492748694061933917072478734193360880811371004965614311836249271779798085784369082984228065597100067264659732809 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (350040503919572181135601823944281092956292978543327275026774227433309464919948341874379175755525504777221813389893534706200266341529294113566556393074488717199597618276845239 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P04AtanShifted.hi) = N3.frac (350040503919572181135601823944281092956292978543327275026774227433309464919948341874379175755525504777221813389893534706200266341529294113566556393074488717199597618276845239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (823283366896259809927152988591721740882532076533068213113643283949110563341635905223320055785417966197959659591695324461821234902948431017736853757090893715760139474830025107 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1750202519599350960078035185611804849361557354453456915752310232401403001203457326159630068784516659818599815591889483403696549630717687549641909313927956051854139580145278573 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P04AtanShifted.lo) = N3.frac (1750202519599350960078035185611804849361557354453456915752310232401403001203457326159630068784516659818599815591889483403696549630717687549641909313927956051854139580145278573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082P04AtanPositive.lo = N3.frac (350040503919572181135601823944281092956292978543327275026774227433309464919948341874379175755525504777221813389893534706200266341529294113566556393074488717199597618276845239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18ee3ceeb5297f97
  have hBridge46 : q11EdgeS004G017082P04AtanPositive.hi = N3.frac (1750202519599350960078035185611804849361557354453456915752310232401403001203457326159630068784516659818599815591889483403696549630717687549641909313927956051854139580145278573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47a313bd651cd6c0
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (350040503919572181135601823944281092956292978543327275026774227433309464919948341874379175755525504777221813389893534706200266341529294113566556393074488717199597618276845239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (350040503919572181135601823944281092956292978543327275026774227433309464919948341874379175755525504777221813389893534706200266341529294113566556393074488717199597618276845239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P04AtanShifted.hi) = q11EdgeS004G017082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1750202519599350960078035185611804849361557354453456915752310232401403001203457326159630068784516659818599815591889483403696549630717687549641909313927956051854139580145278573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1750202519599350960078035185611804849361557354453456915752310232401403001203457326159630068784516659818599815591889483403696549630717687549641909313927956051854139580145278573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P04AtanShifted.lo) = q11EdgeS004G017082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082P04AtanValue_exact : atanI q11EdgeS004G017082P04AtanArgument = q11EdgeS004G017082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082P04AtanArgument q11EdgeS004G017082P04AtanMagnitude q11EdgeS004G017082P04AtanPositive q11EdgeS004G017082P04AtanValue
    q11EdgeS004G017082P04AtanMagnitude_exact q11EdgeS004G017082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P04AtanArgument = N3.frac (479482447708794868811) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (0 : Int) * 263509249462500000000 ≤ (479482447708794868811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479482447708794868811 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P04AtanPositive.lo = N3.frac (350040503919572181135601823944281092956292978543327275026774227433309464919948341874379175755525504777221813389893534706200266341529294113566556393074488717199597618276845239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18ee3ceeb5297f97
  have hBridge10 : q11EdgeS004G017082P04AtanPositive.hi = N3.frac (1750202519599350960078035185611804849361557354453456915752310232401403001203457326159630068784516659818599815591889483403696549630717687549641909313927956051854139580145278573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47a313bd651cd6c0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1174589779201 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (350040503919572181135601823944281092956292978543327275026774227433309464919948341874379175755525504777221813389893534706200266341529294113566556393074488717199597618276845239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 267736797452052362029849624129515765937641191453637619071144389641841544364012719594584470984365932705095198082008866952361895264637955288339160066881247963786796942925758464 rfl
  have hInt13 : (350040503919572181135601823944281092956292978543327275026774227433309464919948341874379175755525504777221813389893534706200266341529294113566556393074488717199597618276845239 : Int) * 1099511627776 < ((1174589779201 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59929602398351439158470664522926909199244677355273166356133076304581448656095203349230865257457073425708558999159896155660752115605172556299025544815289636213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G017082P04AtanPositive.lo) = N3.frac (1174589779201) 1099511627776 := root129_rdn_cert (1174589779201 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1174589779203 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1750202519599350960078035185611804849361557354453456915752310232401403001203457326159630068784516659818599815591889483403696549630717687549641909313927956051854139580145278573 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1338684126855693568190104827791462302842325343395929490212184613462289860792975508537392176815749318761523544935306914148779968264221529562855305907280296689444454360204443647 rfl
  have hInt17 : (1750202519599350960078035185611804849361557354453456915752310232401403001203457326159630068784516659818599815591889483403696549630717687549641909313927956051854139580145278573 : Int) * 1099511627776 ≤ (1174589779203 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 299647872396325437751496615470751072842104000648624436924202716269825104307564106181684504393365711892495240470536901391333268636994109660335622151202391310555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G017082P04AtanPositive.hi) = N3.frac (1174589779203) 1099511627776 := root129_rup_cert (1174589779203 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082P04AtanValue.lo = N3.frac (1174589779201) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G017082P04AtanValue.hi = N3.frac (1174589779203) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1174589779201 : Int) * 1099511627776 = (1174589779201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082P04AtanPositive.lo) = q11EdgeS004G017082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1174589779203 : Int) * 1099511627776 = (1174589779203 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082P04AtanPositive.hi) = q11EdgeS004G017082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082P04 : EV := ⟨⟨((3715900237 : Rat) / 137438953472), ((29727201899 : Rat) / 1099511627776)⟩, ⟨((237996807039 : Rat) / 549755813888), ((475993614079 : Rat) / 1099511627776)⟩, ⟨((1174589779201 : Rat) / 1099511627776), ((1174589779203 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G017082P04AtU_exact : edge q11EdgeS004G017082P04U q11EdgeS004G017082Y = q11EdgeS004G017082P04 := by
  refine q11Edge082_exact q11EdgeS004G017082P04U q11EdgeS004G017082Y q11EdgeS004G017082P04LogArgument q11EdgeS004G017082P04AtanArgument q11EdgeS004G017082P04LogValue q11EdgeS004G017082P04AtanValue q11EdgeS004G017082P04
    q11EdgeS004G017082P04LogArgument_exact q11EdgeS004G017082P04AtanArgument_exact q11EdgeS004G017082P04LogValue_exact q11EdgeS004G017082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P04U = N3.frac (479482447708794868811) (354871197835153445000) := rfl
  have hBridge5 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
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
  have hInt17 : 0 < (354871197835153445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354871197835153444999 rfl
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (479482447708794868811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479482447708794868811 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082P04LogValue.lo = N3.frac (237996807039) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G017082P04LogValue.hi = N3.frac (475993614079) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (237996807039 : Int) * (549755813888 : Int) = (237996807039 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.lo) = N3.frac (237996807039) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (475993614079 : Int) * (1099511627776 : Int) = (475993614079 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.hi) = N3.frac (475993614079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082P04AtanValue.lo = N3.frac (1174589779201) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G017082P04AtanValue.hi = N3.frac (1174589779203) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((237996807039 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-311759006849 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.lo) - (1 : Rat)) = N3.frac (-311759006849) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (479482447708794868811 : Int) * (-311759006849 : Int) * (195092504191274245813342044160000 : Int) = (-149482971699221463863184605486539 : Int) * 354871197835153445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.lo) - (1 : Rat))) = N3.frac (-149482971699221463863184605486539) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (1174589779201 : Int) * (2438656302390928072666775552 : Int) = (1934470444647369393309140625 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082P04AtanValue.lo) = N3.frac (1934470444647369393309140625) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (195092504191274245813342044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-149482971699221463863184605486539 : Int) * 2438656302390928072666775552 + (1934470444647369393309140625 : Int) * 195092504191274245813342044160000) * (195092504191274245813342044160000 : Int) = (5274663872568087601546644513461 : Int) * 195092504191274245813342044160000 * 2438656302390928072666775552 := rfl
  have hBridge57 : ((q11EdgeS004G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P04AtanValue.lo)) = N3.frac (5274663872568087601546644513461) (195092504191274245813342044160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((475993614079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-623518013697 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.hi) - (1 : Rat)) = N3.frac (-623518013697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (479482447708794868811 : Int) * (-623518013697 : Int) * (390185008382548491626684088320000 : Int) = (-298965943397963445278660416104267 : Int) * 354871197835153445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.hi) - (1 : Rat))) = N3.frac (-298965943397963445278660416104267) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (1174589779203 : Int) * (2438656302390928072666775552 : Int) = (1934470444650663258927421875 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082P04AtanValue.hi) = N3.frac (1934470444650663258927421875) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-298965943397963445278660416104267 : Int) * 2438656302390928072666775552 + (1934470444650663258927421875 : Int) * 390185008382548491626684088320000) * (390185008382548491626684088320000 : Int) = (10549327746142676149727083895733 : Int) * 390185008382548491626684088320000 * 2438656302390928072666775552 := rfl
  have hBridge77 : ((q11EdgeS004G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P04AtanValue.hi)) = N3.frac (10549327746142676149727083895733) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (195092504191274245813342044160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (29727201896 : Int) * 195092504191274245813342044160000 ≤ (5274663872568087601546644513461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8362125369563126936655926132736 rfl
  have hInt80 : (5274663872568087601546644513461 : Int) * 1099511627776 < ((29727201896 : Int)+1) * 195092504191274245813342044160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186730378821711118876686118027263 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P04AtanValue.lo))) = N3.frac (29727201896) 1099511627776 := root129_rdn_cert (29727201896 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (390185008382548491626684088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((29727201899 : Int)-1) * 390185008382548491626684088320000 < (10549327746142676149727083895733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343013728165437974598402659319807 rfl
  have hInt84 : (10549327746142676149727083895733 : Int) * 1099511627776 ≤ (29727201899 : Int) * 390185008382548491626684088320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47171280217110517028281429000192 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P04AtanValue.hi))) = N3.frac (29727201899) 1099511627776 := root129_rup_cert (29727201899 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082P04.g.lo = N3.frac (3715900237) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (29727201896 : Int) * 137438953472 = (3715900237 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P04AtanValue.lo))) = q11EdgeS004G017082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082P04.g.hi = N3.frac (29727201899) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29727201899 : Int) * 1099511627776 = (29727201899 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P04AtanValue.hi))) = q11EdgeS004G017082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082P04.l.lo = N3.frac (237996807039) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (237996807039 : Int) * 549755813888 = (237996807039 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.lo) = q11EdgeS004G017082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082P04.l.hi = N3.frac (475993614079) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (475993614079 : Int) * 1099511627776 = (475993614079 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P04LogValue.hi) = q11EdgeS004G017082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082P04.a.lo = N3.frac (1174589779201) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1174589779201 : Int) * 1099511627776 = (1174589779201 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G017082P04AtanValue.lo = q11EdgeS004G017082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082P04.a.hi = N3.frac (1174589779203) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1174589779203 : Int) * 1099511627776 = (1174589779203 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G017082P04AtanValue.hi = q11EdgeS004G017082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082P04_exact : edge (q11EdgeS004G017082X - pinnedEdge 4) q11EdgeS004G017082Y = q11EdgeS004G017082P04 := by
  rw [q11EdgeS004G017082P04U_exact]
  exact q11EdgeS004G017082P04AtU_exact

end Li2Lean.P0.Q11Data
end
