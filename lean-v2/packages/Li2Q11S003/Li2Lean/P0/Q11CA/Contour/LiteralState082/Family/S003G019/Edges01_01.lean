/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G019.Coordinates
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
def q11EdgeS003G019082P01U : Rat := ((1263708548455681288903 : Rat) / 636265140031071422500)
def q11EdgeS003G019082P01LogArgument : Rat := ((1633881495963053513316058972744299350943409 : Rat) / 404833328418758925974888733296173506250000)
def q11EdgeS003G019082P01AtanArgument : Rat := ((1263708548455681288903 : Rat) / 192151504087500000000)
theorem q11EdgeS003G019082P01U_exact : q11EdgeS003G019082X - pinnedEdge 1 = q11EdgeS003G019082P01U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 32 - (12 : Int) * 1272530280062142845000) * (636265140031071422500 : Int) = (1263708548455681288903 : Int) * 1272530280062142845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G019082X - pinnedEdge 1) = N3.frac (1263708548455681288903) (636265140031071422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082P01U = N3.frac (1263708548455681288903) (636265140031071422500) := rfl
  have hInt9 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1263708548455681288903 : Int) * 636265140031071422500 = (1263708548455681288903 : Int) * 636265140031071422500 := rfl
  have hBridge12 : (q11EdgeS003G019082X - pinnedEdge 1) = q11EdgeS003G019082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082P01LogArgument_exact : q11EdgeS003G019082P01U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082P01LogArgument := by
  have hBridge1 : q11EdgeS003G019082P01U = N3.frac (1263708548455681288903) (636265140031071422500) := rfl
  have hInt2 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263708548455681288903 : Int) * (1263708548455681288903 : Int) * (404833328418758925974888733296173506250000 : Int) = (1596959295439964984108402722744299350943409 : Int) * 636265140031071422500 * 636265140031071422500 := rfl
  have hBridge6 : (q11EdgeS003G019082P01U * q11EdgeS003G019082P01U) = N3.frac (1596959295439964984108402722744299350943409) (404833328418758925974888733296173506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01U ^ 2) = (q11EdgeS003G019082P01U * q11EdgeS003G019082P01U) := pow_two q11EdgeS003G019082P01U
  have hBridge8 : (q11EdgeS003G019082P01U ^ 2) = N3.frac (1596959295439964984108402722744299350943409) (404833328418758925974888733296173506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt10 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76860601635000000 : Int) * (76860601635000000 : Int) * (64773332547001428155982197327387761 : Int) = (5907552083694164673225000000000000 : Int) * 254506056012428569 * 254506056012428569 := rfl
  have hBridge14 : (q11EdgeS003G019082Y * q11EdgeS003G019082Y) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G019082Y ^ 2) = (q11EdgeS003G019082Y * q11EdgeS003G019082Y) := pow_two q11EdgeS003G019082Y
  have hBridge16 : (q11EdgeS003G019082Y ^ 2) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := hBridge15.trans hBridge14
  have hInt17 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1596959295439964984108402722744299350943409 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 404833328418758925974888733296173506250000) * (404833328418758925974888733296173506250000 : Int) = (1633881495963053513316058972744299350943409 : Int) * 404833328418758925974888733296173506250000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082P01U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (1633881495963053513316058972744299350943409) (404833328418758925974888733296173506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082P01LogArgument = N3.frac (1633881495963053513316058972744299350943409) (404833328418758925974888733296173506250000) := rfl
  have hInt23 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1633881495963053513316058972744299350943409 : Int) * 404833328418758925974888733296173506250000 = (1633881495963053513316058972744299350943409 : Int) * 404833328418758925974888733296173506250000 := rfl
  have hBridge26 : ((q11EdgeS003G019082P01U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082P01AtanArgument_exact : q11EdgeS003G019082P01U / q11EdgeS003G019082Y = q11EdgeS003G019082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G019082P01U = N3.frac (1263708548455681288903) (636265140031071422500) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1263708548455681288903 : Int) * 254506056012428569 * (192151504087500000000 : Int) = (1263708548455681288903 : Int) * 636265140031071422500 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082P01U / q11EdgeS003G019082Y) = N3.frac (1263708548455681288903) (192151504087500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082P01AtanArgument = N3.frac (1263708548455681288903) (192151504087500000000) := rfl
  have hInt10 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1263708548455681288903 : Int) * 192151504087500000000 = (1263708548455681288903 : Int) * 192151504087500000000 := rfl
  have hBridge13 : (q11EdgeS003G019082P01U / q11EdgeS003G019082Y) = q11EdgeS003G019082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082P01LogK : Int := 2
def q11EdgeS003G019082P01LogDown : Rat := ((1109389702569 : Rat) / 1099511627776)
def q11EdgeS003G019082P01LogUp : Rat := ((554694851285 : Rat) / 549755813888)
def q11EdgeS003G019082P01LogY : Rat := ((9878074793 : Rat) / 2208901330345)
theorem q11EdgeS003G019082P01LogK_exact : logRed q11EdgeS003G019082P01LogArgument = q11EdgeS003G019082P01LogK := by
  have hBridge1 : q11EdgeS003G019082P01LogArgument = N3.frac (1633881495963053513316058972744299350943409) (404833328418758925974888733296173506250000) := rfl
  have hInt2 : (404833328418758925974888733296173506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-148574931251013788338329256826029257902511 : Int) * 1633881495963053513316058972744299350943409 + (599638947423592745041997269360553752417984 : Int) * 404833328418758925974888733296173506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082P01LogArgument.num = (1633881495963053513316058972744299350943409 : Int) ∧ q11EdgeS003G019082P01LogArgument.den = (404833328418758925974888733296173506250000 : Nat) := N3.canonical hInt2 (-148574931251013788338329256826029257902511) (599638947423592745041997269360553752417984) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1633881495963053513316058972744299350943409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1633881495963053513316058972744299350943409 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1633881495963053513316058972744299350943409 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 404833328418758925974888733296173506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (404833328418758925974888733296173506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 404833328418758925974888733296173506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1633881495963053513316058972744299350943409 : Int) * 1 * (1619333313675035703899554933184694025000000 : Int) = (1633881495963053513316058972744299350943409 : Int) * 404833328418758925974888733296173506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082P01LogArgument / pow2z (2 : Int)) = N3.frac (1633881495963053513316058972744299350943409) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1633881495963053513316058972744299350943409 : Int) * 3 ≤ (4 : Int) * 1619333313675035703899554933184694025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1575688766810982275650042814505878047169773 rfl
  have hBridge42 : (q11EdgeS003G019082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt45 : (2 : Int) * 1619333313675035703899554933184694025000000 ≤ (1633881495963053513316058972744299350943409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1662977860539089132149067051863510002830227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G019082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G019082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1633881495963053513316058972744299350943409 : Int) - (Nat.log2 404833328418758925974888733296173506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G019082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G019082P01LogDown_exact : rdn (q11EdgeS003G019082P01LogArgument / pow2z q11EdgeS003G019082P01LogK) = q11EdgeS003G019082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P01LogArgument = N3.frac (1633881495963053513316058972744299350943409) (404833328418758925974888733296173506250000) := rfl
  have hInt10 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1633881495963053513316058972744299350943409 : Int) * 1 * (1619333313675035703899554933184694025000000 : Int) = (1633881495963053513316058972744299350943409 : Int) * 404833328418758925974888733296173506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P01LogArgument / pow2z q11EdgeS003G019082P01LogK) = N3.frac (1633881495963053513316058972744299350943409) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1619333313675035703899554933184694025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1109389702569 : Int) * 1619333313675035703899554933184694025000000 ≤ (1633881495963053513316058972744299350943409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1401901311952891906050624842386460623528384 rfl
  have hInt18 : (1633881495963053513316058972744299350943409 : Int) * 1099511627776 < ((1109389702569 : Int)+1) * 1619333313675035703899554933184694025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217432001722143797848930090798233401471615 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082P01LogArgument / pow2z q11EdgeS003G019082P01LogK)) = N3.frac (1109389702569) 1099511627776 := root129_rdn_cert (1109389702569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P01LogDown = N3.frac (1109389702569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1109389702569 : Int) * 1099511627776 = (1109389702569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082P01LogArgument / pow2z q11EdgeS003G019082P01LogK)) = q11EdgeS003G019082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P01LogUp_exact : rup (q11EdgeS003G019082P01LogArgument / pow2z q11EdgeS003G019082P01LogK) = q11EdgeS003G019082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P01LogArgument = N3.frac (1633881495963053513316058972744299350943409) (404833328418758925974888733296173506250000) := rfl
  have hInt10 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1633881495963053513316058972744299350943409 : Int) * 1 * (1619333313675035703899554933184694025000000 : Int) = (1633881495963053513316058972744299350943409 : Int) * 404833328418758925974888733296173506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P01LogArgument / pow2z q11EdgeS003G019082P01LogK) = N3.frac (1633881495963053513316058972744299350943409) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1619333313675035703899554933184694025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1109389702570 : Int)-1) * 1619333313675035703899554933184694025000000 < (1633881495963053513316058972744299350943409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1401901311952891906050624842386460623528383 rfl
  have hInt18 : (1633881495963053513316058972744299350943409 : Int) * 1099511627776 ≤ (1109389702570 : Int) * 1619333313675035703899554933184694025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217432001722143797848930090798233401471616 rfl
  have hBridge19 : (rup (q11EdgeS003G019082P01LogArgument / pow2z q11EdgeS003G019082P01LogK)) = N3.frac (1109389702570) 1099511627776 := root129_rup_cert (1109389702570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P01LogUp = N3.frac (554694851285) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1109389702570 : Int) * 549755813888 = (554694851285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082P01LogArgument / pow2z q11EdgeS003G019082P01LogK)) = q11EdgeS003G019082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P01LogY_exact : logCoordinate q11EdgeS003G019082P01LogDown = q11EdgeS003G019082P01LogY := by
  have hBridge1 : q11EdgeS003G019082P01LogDown = N3.frac (1109389702569) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1109389702569 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (9878074793 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082P01LogDown - (1 : Rat)) = N3.frac (9878074793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1109389702569 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2208901330345 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082P01LogDown + (1 : Rat)) = N3.frac (2208901330345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9878074793 : Int) * 1099511627776 * (2208901330345 : Int) = (9878074793 : Int) * 1099511627776 * (2208901330345 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082P01LogDown - (1 : Rat)) / (q11EdgeS003G019082P01LogDown + (1 : Rat))) = N3.frac (9878074793) (2208901330345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082P01LogDown = ((q11EdgeS003G019082P01LogDown - (1 : Rat)) / (q11EdgeS003G019082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082P01LogDown = N3.frac (9878074793) (2208901330345) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt23 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9878074793 : Int) * 2208901330345 = (9878074793 : Int) * 2208901330345 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082P01LogDown = q11EdgeS003G019082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082P01LogH0 : Rat := ((1916457961633243682440867305494526573359756101519775283766877454653723666684829820585271335516076925259778030113277004386327612 : Rat) / 1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125)
def q11EdgeS003G019082P01LogH1 : Rat := ((130926550296516775347259041641661751090763355329060904173266899223622822069798957311209520073764925063 : Rat) / 392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125)
def q11EdgeS003G019082P01LogH2 : Rat := ((16100054069127485278784241604134169266830490267459585709170371036387979948512 : Rat) / 80499120440957676596241542850539153691073130285387741407740242624043548953125)
def q11EdgeS003G019082P01LogH3 : Rat := ((2356932889697008536517925352802097372659929226451663 : Rat) / 16498273606328374467039434168134105032596152801783125)
def q11EdgeS003G019082P01LogH4 : Rat := ((53672574146453563913944916 : Rat) / 483045263632791170964083475)
def q11EdgeS003G019082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P01LogP1 : Rat := ((97576361616101992849 : Rat) / 4879245087199910817819025)
def q11EdgeS003G019082P01LogP2 : Rat := ((9521146346236302313688550570509247136801 : Rat) / 23807032620964465320403223907841421403457651950625)
def q11EdgeS003G019082P01LogP3 : Rat := ((929038818880181663988770058167111790863773810926743426736049 : Rat) / 116160346956648883977260523593851592627811154812969323820692990799485640625)
def q11EdgeS003G019082P01LogP4 : Rat := ((90652227746448889537110016876335229625859317819070017154315725699480016408513601 : Rat) / 566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625)
def q11EdgeS003G019082P01LogP5 : Rat := ((8845514555892731484310743030177925260660900691005259050570397943467974157752329196922410266021239249 : Rat) / 2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625)
def q11EdgeS003G019082P01LogP6 : Rat := ((863113126986282990249519961848769687537823844552037308560595675841404481493102343109783513902779197151854620469516130401 : Rat) / 13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625)
theorem q11EdgeS003G019082P01LogH6_exact : hsum (q11EdgeS003G019082P01LogY ^ 2) 6 0 = q11EdgeS003G019082P01LogH6 := by
  have hBridge1 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt2 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge6 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge8 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082P01LogH5_exact : hsum (q11EdgeS003G019082P01LogY ^ 2) 5 1 = q11EdgeS003G019082P01LogH5 := by
  have hBridge1 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt2 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge6 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge8 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97576361616101992849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4879245087199910817819025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH6)) = q11EdgeS003G019082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 5 0 q11EdgeS003G019082P01LogH6 q11EdgeS003G019082P01LogH5 q11EdgeS003G019082P01LogH6_exact hBridge32
theorem q11EdgeS003G019082P01LogH4_exact : hsum (q11EdgeS003G019082P01LogY ^ 2) 4 2 = q11EdgeS003G019082P01LogH4 := by
  have hBridge1 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt2 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge6 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge8 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P01LogH4 = N3.frac (53672574146453563913944916) (483045263632791170964083475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53671695959199018996009275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97576361616101992849 : Int) * (1 : Int) * (53671695959199018996009275 : Int) = (97576361616101992849 : Int) * 4879245087199910817819025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH5) = N3.frac (97576361616101992849) (53671695959199018996009275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53671695959199018996009275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (483045263632791170964083475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53671695959199018996009275 + (97576361616101992849 : Int) * 9) * (483045263632791170964083475 : Int) = (53672574146453563913944916 : Int) * 9 * 53671695959199018996009275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH5)) = N3.frac (53672574146453563913944916) (483045263632791170964083475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (483045263632791170964083475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (483045263632791170964083475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53672574146453563913944916 : Int) * 483045263632791170964083475 = (53672574146453563913944916 : Int) * 483045263632791170964083475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH5)) = q11EdgeS003G019082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 4 1 q11EdgeS003G019082P01LogH5 q11EdgeS003G019082P01LogH4 q11EdgeS003G019082P01LogH5_exact hBridge32
theorem q11EdgeS003G019082P01LogH3_exact : hsum (q11EdgeS003G019082P01LogY ^ 2) 3 3 = q11EdgeS003G019082P01LogH3 := by
  have hBridge1 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt2 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge6 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge8 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P01LogH3 = N3.frac (2356932889697008536517925352802097372659929226451663) (16498273606328374467039434168134105032596152801783125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P01LogH4 = N3.frac (53672574146453563913944916) (483045263632791170964083475) := rfl
  have hInt19 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (483045263632791170964083475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2356896229475482066719919166876300718942307543111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97576361616101992849 : Int) * (53672574146453563913944916 : Int) * (2356896229475482066719919166876300718942307543111875 : Int) = (5237174503781399715169417970950531088811905684 : Int) * 4879245087199910817819025 * 483045263632791170964083475 := rfl
  have hBridge23 : ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH4) = N3.frac (5237174503781399715169417970950531088811905684) (2356896229475482066719919166876300718942307543111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2356896229475482066719919166876300718942307543111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16498273606328374467039434168134105032596152801783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2356896229475482066719919166876300718942307543111875 + (5237174503781399715169417970950531088811905684 : Int) * 7) * (16498273606328374467039434168134105032596152801783125 : Int) = (2356932889697008536517925352802097372659929226451663 : Int) * 7 * 2356896229475482066719919166876300718942307543111875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH4)) = N3.frac (2356932889697008536517925352802097372659929226451663) (16498273606328374467039434168134105032596152801783125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16498273606328374467039434168134105032596152801783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16498273606328374467039434168134105032596152801783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2356932889697008536517925352802097372659929226451663 : Int) * 16498273606328374467039434168134105032596152801783125 = (2356932889697008536517925352802097372659929226451663 : Int) * 16498273606328374467039434168134105032596152801783125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH4)) = q11EdgeS003G019082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 3 2 q11EdgeS003G019082P01LogH4 q11EdgeS003G019082P01LogH3 q11EdgeS003G019082P01LogH4_exact hBridge32
theorem q11EdgeS003G019082P01LogH2_exact : hsum (q11EdgeS003G019082P01LogY ^ 2) 2 4 = q11EdgeS003G019082P01LogH2 := by
  have hBridge1 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt2 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge6 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge8 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P01LogH2 = N3.frac (16100054069127485278784241604134169266830490267459585709170371036387979948512) (80499120440957676596241542850539153691073130285387741407740242624043548953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P01LogH3 = N3.frac (2356932889697008536517925352802097372659929226451663) (16498273606328374467039434168134105032596152801783125) := rfl
  have hInt19 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16498273606328374467039434168134105032596152801783125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80499120440957676596241542850539153691073130285387741407740242624043548953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97576361616101992849 : Int) * (2356932889697008536517925352802097372659929226451663 : Int) * (80499120440957676596241542850539153691073130285387741407740242624043548953125 : Int) = (229980935949959535933034026338528615864210382037427622322511579270157887 : Int) * 4879245087199910817819025 * 16498273606328374467039434168134105032596152801783125 := rfl
  have hBridge23 : ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH3) = N3.frac (229980935949959535933034026338528615864210382037427622322511579270157887) (80499120440957676596241542850539153691073130285387741407740242624043548953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80499120440957676596241542850539153691073130285387741407740242624043548953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80499120440957676596241542850539153691073130285387741407740242624043548953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80499120440957676596241542850539153691073130285387741407740242624043548953125 + (229980935949959535933034026338528615864210382037427622322511579270157887 : Int) * 5) * (80499120440957676596241542850539153691073130285387741407740242624043548953125 : Int) = (16100054069127485278784241604134169266830490267459585709170371036387979948512 : Int) * 5 * 80499120440957676596241542850539153691073130285387741407740242624043548953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH3)) = N3.frac (16100054069127485278784241604134169266830490267459585709170371036387979948512) (80499120440957676596241542850539153691073130285387741407740242624043548953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80499120440957676596241542850539153691073130285387741407740242624043548953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80499120440957676596241542850539153691073130285387741407740242624043548953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16100054069127485278784241604134169266830490267459585709170371036387979948512 : Int) * 80499120440957676596241542850539153691073130285387741407740242624043548953125 = (16100054069127485278784241604134169266830490267459585709170371036387979948512 : Int) * 80499120440957676596241542850539153691073130285387741407740242624043548953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH3)) = q11EdgeS003G019082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 2 3 q11EdgeS003G019082P01LogH3 q11EdgeS003G019082P01LogH2 q11EdgeS003G019082P01LogH3_exact hBridge32
theorem q11EdgeS003G019082P01LogH1_exact : hsum (q11EdgeS003G019082P01LogY ^ 2) 1 5 = q11EdgeS003G019082P01LogH1 := by
  have hBridge1 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt2 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge6 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge8 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P01LogH1 = N3.frac (130926550296516775347259041641661751090763355329060904173266899223622822069798957311209520073764925063) (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P01LogH2 = N3.frac (16100054069127485278784241604134169266830490267459585709170371036387979948512) (80499120440957676596241542850539153691073130285387741407740242624043548953125) := rfl
  have hInt19 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80499120440957676596241542850539153691073130285387741407740242624043548953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97576361616101992849 : Int) * (16100054069127485278784241604134169266830490267459585709170371036387979948512 : Int) * (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 : Int) = (1570984697887977855550932086775096385019515486613977375725998906738324197500152265859695612190688 : Int) * 4879245087199910817819025 * 80499120440957676596241542850539153691073130285387741407740242624043548953125 := rfl
  have hBridge23 : ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH2) = N3.frac (1570984697887977855550932086775096385019515486613977375725998906738324197500152265859695612190688) (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 + (1570984697887977855550932086775096385019515486613977375725998906738324197500152265859695612190688 : Int) * 3) * (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 : Int) = (130926550296516775347259041641661751090763355329060904173266899223622822069798957311209520073764925063 : Int) * 3 * 392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH2)) = N3.frac (130926550296516775347259041641661751090763355329060904173266899223622822069798957311209520073764925063) (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130926550296516775347259041641661751090763355329060904173266899223622822069798957311209520073764925063 : Int) * 392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 = (130926550296516775347259041641661751090763355329060904173266899223622822069798957311209520073764925063 : Int) * 392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH2)) = q11EdgeS003G019082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 1 4 q11EdgeS003G019082P01LogH2 q11EdgeS003G019082P01LogH1 q11EdgeS003G019082P01LogH2_exact hBridge32
theorem q11EdgeS003G019082P01LogH0_exact : hsum (q11EdgeS003G019082P01LogY ^ 2) 0 6 = q11EdgeS003G019082P01LogH0 := by
  have hBridge1 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt2 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge6 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge8 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P01LogH0 = N3.frac (1916457961633243682440867305494526573359756101519775283766877454653723666684829820585271335516076925259778030113277004386327612) (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P01LogH1 = N3.frac (130926550296516775347259041641661751090763355329060904173266899223622822069798957311209520073764925063) (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125) := rfl
  have hInt19 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97576361616101992849 : Int) * (130926550296516775347259041641661751090763355329060904173266899223622822069798957311209520073764925063 : Int) * (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 : Int) = (12775336416881686468368865762346349229586150316158023271493424732838397616562341830742646053572896961112675556671446874487 : Int) * 4879245087199910817819025 * 392774937935456662108210472128724927983135007440722870587673519674148251236804371476830981134458203125 := rfl
  have hBridge23 : ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH1) = N3.frac (12775336416881686468368865762346349229586150316158023271493424732838397616562341830742646053572896961112675556671446874487) (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 + (12775336416881686468368865762346349229586150316158023271493424732838397616562341830742646053572896961112675556671446874487 : Int) * 1) * (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 : Int) = (1916457961633243682440867305494526573359756101519775283766877454653723666684829820585271335516076925259778030113277004386327612 : Int) * 1 * 1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH1)) = N3.frac (1916457961633243682440867305494526573359756101519775283766877454653723666684829820585271335516076925259778030113277004386327612) (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1916457961633243682440867305494526573359756101519775283766877454653723666684829820585271335516076925259778030113277004386327612 : Int) * 1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 = (1916457961633243682440867305494526573359756101519775283766877454653723666684829820585271335516076925259778030113277004386327612 : Int) * 1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P01LogY ^ 2) * q11EdgeS003G019082P01LogH1)) = q11EdgeS003G019082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 0 5 q11EdgeS003G019082P01LogH1 q11EdgeS003G019082P01LogH0 q11EdgeS003G019082P01LogH1_exact hBridge32
theorem q11EdgeS003G019082P01LogP0_exact : (q11EdgeS003G019082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P01LogP0 := by
  have hBridge1 : q11EdgeS003G019082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082P01LogP1_exact : (q11EdgeS003G019082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P01LogP1 := by
  have hBridge1 : q11EdgeS003G019082P01LogP1 = N3.frac (97576361616101992849) (4879245087199910817819025) := rfl
  have hBridge2 : q11EdgeS003G019082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt4 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge8 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge10 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (97576361616101992849 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 1 * 4879245087199910817819025 := rfl
  have hBridge15 : (q11EdgeS003G019082P01LogP0 * (q11EdgeS003G019082P01LogY ^ 2)) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97576361616101992849 : Int) * 4879245087199910817819025 = (97576361616101992849 : Int) * 4879245087199910817819025 := rfl
  have hBridge19 : (q11EdgeS003G019082P01LogP0 * (q11EdgeS003G019082P01LogY ^ 2)) = q11EdgeS003G019082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 0 q11EdgeS003G019082P01LogP0 q11EdgeS003G019082P01LogP1 q11EdgeS003G019082P01LogP0_exact hBridge19
theorem q11EdgeS003G019082P01LogP2_exact : (q11EdgeS003G019082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P01LogP2 := by
  have hBridge1 : q11EdgeS003G019082P01LogP2 = N3.frac (9521146346236302313688550570509247136801) (23807032620964465320403223907841421403457651950625) := rfl
  have hBridge2 : q11EdgeS003G019082P01LogP1 = N3.frac (97576361616101992849) (4879245087199910817819025) := rfl
  have hBridge3 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt4 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge8 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge10 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge9.trans hBridge8
  have hInt11 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23807032620964465320403223907841421403457651950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97576361616101992849 : Int) * (97576361616101992849 : Int) * (23807032620964465320403223907841421403457651950625 : Int) = (9521146346236302313688550570509247136801 : Int) * 4879245087199910817819025 * 4879245087199910817819025 := rfl
  have hBridge15 : (q11EdgeS003G019082P01LogP1 * (q11EdgeS003G019082P01LogY ^ 2)) = N3.frac (9521146346236302313688550570509247136801) (23807032620964465320403223907841421403457651950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23807032620964465320403223907841421403457651950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23807032620964465320403223907841421403457651950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9521146346236302313688550570509247136801 : Int) * 23807032620964465320403223907841421403457651950625 = (9521146346236302313688550570509247136801 : Int) * 23807032620964465320403223907841421403457651950625 := rfl
  have hBridge19 : (q11EdgeS003G019082P01LogP1 * (q11EdgeS003G019082P01LogY ^ 2)) = q11EdgeS003G019082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 1 q11EdgeS003G019082P01LogP1 q11EdgeS003G019082P01LogP2 q11EdgeS003G019082P01LogP1_exact hBridge19
theorem q11EdgeS003G019082P01LogP3_exact : (q11EdgeS003G019082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P01LogP3 := by
  have hBridge1 : q11EdgeS003G019082P01LogP3 = N3.frac (929038818880181663988770058167111790863773810926743426736049) (116160346956648883977260523593851592627811154812969323820692990799485640625) := rfl
  have hBridge2 : q11EdgeS003G019082P01LogP2 = N3.frac (9521146346236302313688550570509247136801) (23807032620964465320403223907841421403457651950625) := rfl
  have hBridge3 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt4 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge8 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge10 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge9.trans hBridge8
  have hInt11 : (23807032620964465320403223907841421403457651950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116160346956648883977260523593851592627811154812969323820692990799485640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9521146346236302313688550570509247136801 : Int) * (97576361616101992849 : Int) * (116160346956648883977260523593851592627811154812969323820692990799485640625 : Int) = (929038818880181663988770058167111790863773810926743426736049 : Int) * 23807032620964465320403223907841421403457651950625 * 4879245087199910817819025 := rfl
  have hBridge15 : (q11EdgeS003G019082P01LogP2 * (q11EdgeS003G019082P01LogY ^ 2)) = N3.frac (929038818880181663988770058167111790863773810926743426736049) (116160346956648883977260523593851592627811154812969323820692990799485640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (116160346956648883977260523593851592627811154812969323820692990799485640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (116160346956648883977260523593851592627811154812969323820692990799485640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (929038818880181663988770058167111790863773810926743426736049 : Int) * 116160346956648883977260523593851592627811154812969323820692990799485640625 = (929038818880181663988770058167111790863773810926743426736049 : Int) * 116160346956648883977260523593851592627811154812969323820692990799485640625 := rfl
  have hBridge19 : (q11EdgeS003G019082P01LogP2 * (q11EdgeS003G019082P01LogY ^ 2)) = q11EdgeS003G019082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 2 q11EdgeS003G019082P01LogP2 q11EdgeS003G019082P01LogP3 q11EdgeS003G019082P01LogP2_exact hBridge19
theorem q11EdgeS003G019082P01LogP4_exact : (q11EdgeS003G019082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P01LogP4 := by
  have hBridge1 : q11EdgeS003G019082P01LogP4 = N3.frac (90652227746448889537110016876335229625859317819070017154315725699480016408513601) (566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625) := rfl
  have hBridge2 : q11EdgeS003G019082P01LogP3 = N3.frac (929038818880181663988770058167111790863773810926743426736049) (116160346956648883977260523593851592627811154812969323820692990799485640625) := rfl
  have hBridge3 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt4 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge8 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge10 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge9.trans hBridge8
  have hInt11 : (116160346956648883977260523593851592627811154812969323820692990799485640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (929038818880181663988770058167111790863773810926743426736049 : Int) * (97576361616101992849 : Int) * (566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625 : Int) = (90652227746448889537110016876335229625859317819070017154315725699480016408513601 : Int) * 116160346956648883977260523593851592627811154812969323820692990799485640625 * 4879245087199910817819025 := rfl
  have hBridge15 : (q11EdgeS003G019082P01LogP3 * (q11EdgeS003G019082P01LogY ^ 2)) = N3.frac (90652227746448889537110016876335229625859317819070017154315725699480016408513601) (566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90652227746448889537110016876335229625859317819070017154315725699480016408513601 : Int) * 566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625 = (90652227746448889537110016876335229625859317819070017154315725699480016408513601 : Int) * 566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625 := rfl
  have hBridge19 : (q11EdgeS003G019082P01LogP3 * (q11EdgeS003G019082P01LogY ^ 2)) = q11EdgeS003G019082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 3 q11EdgeS003G019082P01LogP3 q11EdgeS003G019082P01LogP4 q11EdgeS003G019082P01LogP3_exact hBridge19
theorem q11EdgeS003G019082P01LogP5_exact : (q11EdgeS003G019082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P01LogP5 := by
  have hBridge1 : q11EdgeS003G019082P01LogP5 = N3.frac (8845514555892731484310743030177925260660900691005259050570397943467974157752329196922410266021239249) (2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625) := rfl
  have hBridge2 : q11EdgeS003G019082P01LogP4 = N3.frac (90652227746448889537110016876335229625859317819070017154315725699480016408513601) (566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625) := rfl
  have hBridge3 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt4 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge8 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge10 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge9.trans hBridge8
  have hInt11 : (566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90652227746448889537110016876335229625859317819070017154315725699480016408513601 : Int) * (97576361616101992849 : Int) * (2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625 : Int) = (8845514555892731484310743030177925260660900691005259050570397943467974157752329196922410266021239249 : Int) * 566774802215666179088326799608549679629343445080408182666195555085351011885720593761660867437890625 * 4879245087199910817819025 := rfl
  have hBridge15 : (q11EdgeS003G019082P01LogP4 * (q11EdgeS003G019082P01LogY ^ 2)) = N3.frac (8845514555892731484310743030177925260660900691005259050570397943467974157752329196922410266021239249) (2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8845514555892731484310743030177925260660900691005259050570397943467974157752329196922410266021239249 : Int) * 2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625 = (8845514555892731484310743030177925260660900691005259050570397943467974157752329196922410266021239249 : Int) * 2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625 := rfl
  have hBridge19 : (q11EdgeS003G019082P01LogP4 * (q11EdgeS003G019082P01LogY ^ 2)) = q11EdgeS003G019082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 4 q11EdgeS003G019082P01LogP4 q11EdgeS003G019082P01LogP5 q11EdgeS003G019082P01LogP4_exact hBridge19
theorem q11EdgeS003G019082P01LogP6_exact : (q11EdgeS003G019082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P01LogP6 := by
  have hBridge1 : q11EdgeS003G019082P01LogP6 = N3.frac (863113126986282990249519961848769687537823844552037308560595675841404481493102343109783513902779197151854620469516130401) (13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625) := rfl
  have hBridge2 : q11EdgeS003G019082P01LogP5 = N3.frac (8845514555892731484310743030177925260660900691005259050570397943467974157752329196922410266021239249) (2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625) := rfl
  have hBridge3 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hInt4 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge8 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge10 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge9.trans hBridge8
  have hInt11 : (2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8845514555892731484310743030177925260660900691005259050570397943467974157752329196922410266021239249 : Int) * (97576361616101992849 : Int) * (13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625 : Int) = (863113126986282990249519961848769687537823844552037308560595675841404481493102343109783513902779197151854620469516130401 : Int) * 2765433169259490332978930644485951265527455289133418651866675268728702493920942652587937363448807146266691078553708994140625 * 4879245087199910817819025 := rfl
  have hBridge15 : (q11EdgeS003G019082P01LogP5 * (q11EdgeS003G019082P01LogY ^ 2)) = N3.frac (863113126986282990249519961848769687537823844552037308560595675841404481493102343109783513902779197151854620469516130401) (13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (863113126986282990249519961848769687537823844552037308560595675841404481493102343109783513902779197151854620469516130401 : Int) * 13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625 = (863113126986282990249519961848769687537823844552037308560595675841404481493102343109783513902779197151854620469516130401 : Int) * 13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625 := rfl
  have hBridge19 : (q11EdgeS003G019082P01LogP5 * (q11EdgeS003G019082P01LogY ^ 2)) = q11EdgeS003G019082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01LogY ^ 2) 5 q11EdgeS003G019082P01LogP5 q11EdgeS003G019082P01LogP6 q11EdgeS003G019082P01LogP5_exact hBridge19
def q11EdgeS003G019082P01LogPositive : QI := ⟨((767040367879 : Rat) / 549755813888), ((95880045985 : Rat) / 68719476736)⟩
theorem q11EdgeS003G019082P01LogPositive_exact : logPos q11EdgeS003G019082P01LogArgument q11EdgeS003G019082P01LogK = q11EdgeS003G019082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082P01LogArgument q11EdgeS003G019082P01LogK q11EdgeS003G019082P01LogDown q11EdgeS003G019082P01LogUp q11EdgeS003G019082P01LogY q11EdgeS003G019082P01LogH0 q11EdgeS003G019082P01LogP6 q11EdgeS003G019082P01LogPositive
    q11EdgeS003G019082P01LogDown_exact q11EdgeS003G019082P01LogUp_exact q11EdgeS003G019082P01LogY_exact q11EdgeS003G019082P01LogH0_exact q11EdgeS003G019082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P01LogDown = N3.frac (1109389702569) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082P01LogUp = N3.frac (554694851285) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G019082P01LogY = N3.frac (9878074793) (2208901330345) := rfl
  have hBridge7 : q11EdgeS003G019082P01LogH0 = N3.frac (1916457961633243682440867305494526573359756101519775283766877454653723666684829820585271335516076925259778030113277004386327612) (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125) := rfl
  have hBridge8 : q11EdgeS003G019082P01LogP6 = N3.frac (863113126986282990249519961848769687537823844552037308560595675841404481493102343109783513902779197151854620469516130401) (13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1109389702569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1109389702568 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2208901330345 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2208901330344 rfl
  have hInt15 : (0 : Int) * 2208901330345 ≤ (9878074793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9878074793 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G019082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9878074793 : Int) * (1916457961633243682440867305494526573359756101519775283766877454653723666684829820585271335516076925259778030113277004386327612 : Int) * (4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125 : Int) = (18930915082653505530345628043463313343773672067050441221602014273134948295466951326218081286426805121657558336037156511655133217937084316 : Int) * 2208901330345 * 1916445186296826800754398936628764227010526515369459125743605961228990828287213258243440592870023352362816917437720332939453125 := rfl
  have hBridge21 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogH0) = N3.frac (18930915082653505530345628043463313343773672067050441221602014273134948295466951326218081286426805121657558336037156511655133217937084316) (4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18930915082653505530345628043463313343773672067050441221602014273134948295466951326218081286426805121657558336037156511655133217937084316 : Int) * (4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125 : Int) = (37861830165307011060691256086926626687547344134100882443204028546269896590933902652436162572853610243315116672074313023310266435874168632 : Int) * 1 * 4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogH0)) = N3.frac (37861830165307011060691256086926626687547344134100882443204028546269896590933902652436162572853610243315116672074313023310266435874168632) (4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29805205315067213145165444020683855655805860133180124243612434664000709564928187774306722286339832543956474800855388191716381693399743830415072089117076416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9878074793 : Int) * (863113126986282990249519961848769687537823844552037308560595675841404481493102343109783513902779197151854620469516130401 : Int) * (29805205315067213145165444020683855655805860133180124243612434664000709564928187774306722286339832543956474800855388191716381693399743830415072089117076416015625 : Int) = (8525896023190610062748447915488653528529863952943830114487983258593776674354249258841989760370008240030512519660509112621019081993 : Int) * 2208901330345 * 13493226205089047641801964320543995491739860416730281202664895696849130218738759982928639955243927423139955210164187661659716122370727065566650390625 := rfl
  have hBridge31 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) = N3.frac (8525896023190610062748447915488653528529863952943830114487983258593776674354249258841989760370008240030512519660509112621019081993) (29805205315067213145165444020683855655805860133180124243612434664000709564928187774306722286339832543956474800855388191716381693399743830415072089117076416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2208901330345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (9878074793 : Int) * (9878074793 : Int) * (4879245087199910817819025 : Int) = (97576361616101992849 : Int) * 2208901330345 * 2208901330345 := rfl
  have hBridge36 : (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) = N3.frac (97576361616101992849) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G019082P01LogY ^ 2) = (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogY) := pow_two q11EdgeS003G019082P01LogY
  have hBridge38 : (q11EdgeS003G019082P01LogY ^ 2) = N3.frac (97576361616101992849) (4879245087199910817819025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4879245087199910817819025 - (97576361616101992849 : Int) * 1) * (4879245087199910817819025 : Int) = (4879147510838294715826176 : Int) * 1 * 4879245087199910817819025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2)) = N3.frac (4879147510838294715826176) (4879245087199910817819025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (29805205315067213145165444020683855655805860133180124243612434664000709564928187774306722286339832543956474800855388191716381693399743830415072089117076416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4879245087199910817819025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29804609263128872379810373672226430921248810997096634116812386393783038750833460100325937092736394203952444441303283442301844253463330591931569589452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4879147510838294715826176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8525896023190610062748447915488653528529863952943830114487983258593776674354249258841989760370008240030512519660509112621019081993 : Int) * 4879245087199910817819025 * (29804609263128872379810373672226430921248810997096634116812386393783038750833460100325937092736394203952444441303283442301844253463330591931569589452800000000000 : Int) = (8525896023190610062748447915488653528529863952943830114487983258593776674354249258841989760370008240030512519660509112621019081993 : Int) * 29805205315067213145165444020683855655805860133180124243612434664000709564928187774306722286339832543956474800855388191716381693399743830415072089117076416015625 * (4879147510838294715826176 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) / ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2))) = N3.frac (8525896023190610062748447915488653528529863952943830114487983258593776674354249258841989760370008240030512519660509112621019081993) (29804609263128872379810373672226430921248810997096634116812386393783038750833460100325937092736394203952444441303283442301844253463330591931569589452800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (29804609263128872379810373672226430921248810997096634116812386393783038750833460100325937092736394203952444441303283442301844253463330591931569589452800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14902304631564436189905186836113215460624405498548317058406193196891519375416730050162968546368197101976222220651641721150922126731665295965784794726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8525896023190610062748447915488653528529863952943830114487983258593776674354249258841989760370008240030512519660509112621019081993 : Int) * (14902304631564436189905186836113215460624405498548317058406193196891519375416730050162968546368197101976222220651641721150922126731665295965784794726400000000000 : Int) = (8525896023190610062748447915488653528529863952943830114487983258593776674354249258841989760370008240030512519660509112621019081993 : Int) * 1 * 29804609263128872379810373672226430921248810997096634116812386393783038750833460100325937092736394203952444441303283442301844253463330591931569589452800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) / ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2)))) = N3.frac (8525896023190610062748447915488653528529863952943830114487983258593776674354249258841989760370008240030512519660509112621019081993) (14902304631564436189905186836113215460624405498548317058406193196891519375416730050162968546368197101976222220651641721150922126731665295965784794726400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G019082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G019082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G019082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G019082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((554694851285 : Int) * 1099511627776 - (1109389702569 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G019082P01LogUp - q11EdgeS003G019082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1109389702569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1109389702569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1109389702569 : Int) = (1 : Int) * 1099511627776 * (1109389702569 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G019082P01LogUp - q11EdgeS003G019082P01LogDown) / q11EdgeS003G019082P01LogDown) = N3.frac (1) (1109389702569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (14902304631564436189905186836113215460624405498548317058406193196891519375416730050162968546368197101976222220651641721150922126731665295965784794726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3442432369891384759868098159142152771404237670164661240491830628481940975721264641587645734211053530556507332970529237585863011275014683368096287581798400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((37861830165307011060691256086926626687547344134100882443204028546269896590933902652436162572853610243315116672074313023310266435874168632 : Int) * 14902304631564436189905186836113215460624405498548317058406193196891519375416730050162968546368197101976222220651641721150922126731665295965784794726400000000000 - (8525896023190610062748447915488653528529863952943830114487983258593776674354249258841989760370008240030512519660509112621019081993 : Int) * 4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125) * (3442432369891384759868098159142152771404237670164661240491830628481940975721264641587645734211053530556507332970529237585863011275014683368096287581798400000000000 : Int) = (30788909067806660593566530021126701943593969587643944246801419021544741625212701654425906474776006076668256528097783966160236923952344999445837557009404096011489 : Int) * 4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125 * 14902304631564436189905186836113215460624405498548317058406193196891519375416730050162968546368197101976222220651641721150922126731665295965784794726400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) / ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2))))) = N3.frac (30788909067806660593566530021126701943593969587643944246801419021544741625212701654425906474776006076668256528097783966160236923952344999445837557009404096011489) (3442432369891384759868098159142152771404237670164661240491830628481940975721264641587645734211053530556507332970529237585863011275014683368096287581798400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G019082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3442432369891384759868098159142152771404237670164661240491830628481940975721264641587645734211053530556507332970529237585863011275014683368096287581798400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((30788909067806660593566530021126701943593969587643944246801419021544741625212701654425906474776006076668256528097783966160236923952344999445837557009404096011489 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3442432369891384759868098159142152771404237670164661240491830628481940975721264641587645734211053530556507332970529237585863011275014683368096287581798400000000000) * (33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000 : Int) = (46904428632664207839848841992774965457578316538860487859979948248571144327857957340319818969241116783984561099822383181372724849137147943130375371954379722514782505572569 : Int) * 3442432369891384759868098159142152771404237670164661240491830628481940975721264641587645734211053530556507332970529237585863011275014683368096287581798400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) / ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2))))) + ((q11EdgeS003G019082P01LogK : Rat) * L2.lo)) = N3.frac (46904428632664207839848841992774965457578316538860487859979948248571144327857957340319818969241116783984561099822383181372724849137147943130375371954379722514782505572569) (33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (14902304631564436189905186836113215460624405498548317058406193196891519375416730050162968546368197101976222220651641721150922126731665295965784794726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((37861830165307011060691256086926626687547344134100882443204028546269896590933902652436162572853610243315116672074313023310266435874168632 : Int) * 14902304631564436189905186836113215460624405498548317058406193196891519375416730050162968546368197101976222220651641721150922126731665295965784794726400000000000 + (8525896023190610062748447915488653528529863952943830114487983258593776674354249258841989760370008240030512519660509112621019081993 : Int) * 4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125) * (688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000 : Int) = (6157781813561332118713306005013133181261606287326745436751435390345107754294550233463870948049266180043983937136556647090236146169288356705798553408062982378451 : Int) * 4233238321544332084238442060730130650436897602118495352038151845136190331785428823886657963460570104705442988039852472114014332149267578125 * 14902304631564436189905186836113215460624405498548317058406193196891519375416730050162968546368197101976222220651641721150922126731665295965784794726400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) / ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2))))) = N3.frac (6157781813561332118713306005013133181261606287326745436751435390345107754294550233463870948049266180043983937136556647090236146169288356705798553408062982378451) (688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1109389702569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6157781813561332118713306005013133181261606287326745436751435390345107754294550233463870948049266180043983937136556647090236146169288356705798553408062982378451 : Int) * 1109389702569 + (1 : Int) * 688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000) * (688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000 : Int) = (6157781814181931419737966093024828139062626260461548493828333791752488886894596966811704329183907317155061879245575897328484611659018696199563183198782982378451 : Int) * 688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000 * 1109389702569 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) / ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2))))) + ((q11EdgeS003G019082P01LogUp - q11EdgeS003G019082P01LogDown) / q11EdgeS003G019082P01LogDown)) = N3.frac (6157781814181931419737966093024828139062626260461548493828333791752488886894596966811704329183907317155061879245575897328484611659018696199563183198782982378451) (688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G019082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6157781814181931419737966093024828139062626260461548493828333791752488886894596966811704329183907317155061879245575897328484611659018696199563183198782982378451 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000) * (33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000 : Int) = (46904428632694510540161421730897819053979247769650996685811478768859689496707995860208456636453871274143568368734025784708615481952419495442130297555302966485651241658151 : Int) * 688486473978276951973619631828430554280847534032932248098366125696388195144252928317529146842210706111301466594105847517172602255002936673619257516359680000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) / ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2))))) + ((q11EdgeS003G019082P01LogUp - q11EdgeS003G019082P01LogDown) / q11EdgeS003G019082P01LogDown)) + ((q11EdgeS003G019082P01LogK : Rat) * L2.hi)) = N3.frac (46904428632694510540161421730897819053979247769650996685811478768859689496707995860208456636453871274143568368734025784708615481952419495442130297555302966485651241658151) (33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1534080735758 : Int) * 33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000 ≤ (46904428632664207839848841992774965457578316538860487859979948248571144327857957340319818969241116783984561099822383181372724849137147943130375371954379722514782505572569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21314471661248018192759713361493157826862905918964349785062812058260261723652638202935839293518936667936335465383304752607619259860880359086037575307708924703132084076544 rfl
  have hInt114 : (46904428632664207839848841992774965457578316538860487859979948248571144327857957340319818969241116783984561099822383181372724849137147943130375371954379722514782505572569 : Int) * 1099511627776 < ((1534080735758 : Int)+1) * 33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12303031950972536102827182723879427831381602578737420141615221423008693117375336812568513579635882966404556458157019833191824209621684908180527733108291075296867915923455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) / ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2))))) + ((q11EdgeS003G019082P01LogK : Rat) * L2.lo))) = N3.frac (1534080735758) 1099511627776 := root129_rdn_cert (1534080735758 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1534080735760 : Int)-1) * 33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000 < (46904428632694510540161421730897819053979247769650996685811478768859689496707995860208456636453871274143568368734025784708615481952419495442130297555302966485651241658151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21015139395720315770427377721044204857325887762583178966267270386197929925682414911594560803747172342851762253638377536238121784142309158476363213735970862989147348402175 rfl
  have hInt118 : (46904428632694510540161421730897819053979247769650996685811478768859689496707995860208456636453871274143568368734025784708615481952419495442130297555302966485651241658151 : Int) * 1099511627776 ≤ (1534080735760 : Int) * 33617503612220554295586896085372585658244508497701769926678033481268954841027975015504352873154819634340891923540324585799443469482565267266565308416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12602364216500238525159518364328380800918620735118590960410763095071024915345560103909792069407647291489129669901947049561321685340256108790202094680029137010852651597824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) / ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2))))) + ((q11EdgeS003G019082P01LogUp - q11EdgeS003G019082P01LogDown) / q11EdgeS003G019082P01LogDown)) + ((q11EdgeS003G019082P01LogK : Rat) * L2.hi))) = N3.frac (1534080735760) 1099511627776 := root129_rup_cert (1534080735760 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G019082P01LogPositive.lo = N3.frac (767040367879) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G019082P01LogPositive.hi = N3.frac (95880045985) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1534080735758 : Int) * 549755813888 = (767040367879 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) / ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2))))) + ((q11EdgeS003G019082P01LogK : Rat) * L2.lo))) = q11EdgeS003G019082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1534080735760 : Int) * 68719476736 = (95880045985 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P01LogY * q11EdgeS003G019082P01LogP6) / ((1 : Rat) - (q11EdgeS003G019082P01LogY ^ 2))))) + ((q11EdgeS003G019082P01LogUp - q11EdgeS003G019082P01LogDown) / q11EdgeS003G019082P01LogDown)) + ((q11EdgeS003G019082P01LogK : Rat) * L2.hi))) = q11EdgeS003G019082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G019082P01LogValue : QI := ⟨((767040367879 : Rat) / 549755813888), ((95880045985 : Rat) / 68719476736)⟩
theorem q11EdgeS003G019082P01LogValue_exact : logI q11EdgeS003G019082P01LogArgument = q11EdgeS003G019082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082P01LogArgument q11EdgeS003G019082P01LogK q11EdgeS003G019082P01LogPositive q11EdgeS003G019082P01LogValue q11EdgeS003G019082P01LogK_exact q11EdgeS003G019082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P01LogArgument = N3.frac (1633881495963053513316058972744299350943409) (404833328418758925974888733296173506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (404833328418758925974888733296173506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404833328418758925974888733296173506249999 rfl
  have hInt7 : (0 : Int) * 404833328418758925974888733296173506250000 < (1633881495963053513316058972744299350943409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1633881495963053513316058972744299350943408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P01LogPositive.lo = N3.frac (767040367879) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G019082P01LogPositive.hi = N3.frac (95880045985) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G019082P01LogValue.lo = N3.frac (767040367879) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G019082P01LogValue.hi = N3.frac (95880045985) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (767040367879 : Int) * 549755813888 = (767040367879 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G019082P01LogPositive.lo = q11EdgeS003G019082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (95880045985 : Int) * 68719476736 = (95880045985 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G019082P01LogPositive.hi = q11EdgeS003G019082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082P01AtanMagnitude : Rat := ((1263708548455681288903 : Rat) / 192151504087500000000)
def q11EdgeS003G019082P01AtanReduced : Rat := ((192151504087500000000 : Rat) / 1263708548455681288903)
def q11EdgeS003G019082P01AtanRatio : Rat := ((-495102532105681288903 : Rat) / 5246985697910225155612)
def q11EdgeS003G019082P01AtanDown : Rat := ((-25937320127 : Rat) / 274877906944)
def q11EdgeS003G019082P01AtanUp : Rat := ((-103749280507 : Rat) / 1099511627776)
def q11EdgeS003G019082P01AtanIndex : Nat := 1
theorem q11EdgeS003G019082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082P01AtanArgument = q11EdgeS003G019082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082P01AtanArgument = N3.frac (1263708548455681288903) (192151504087500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192151504087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192151504087499999999 rfl
  have hInt5 : (0 : Int) * 192151504087500000000 ≤ (1263708548455681288903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1263708548455681288903 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082P01AtanMagnitude = N3.frac (1263708548455681288903) (192151504087500000000) := rfl
  have hInt8 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1263708548455681288903 : Int) * 192151504087500000000 = (1263708548455681288903 : Int) * 192151504087500000000 := rfl
  have hBridge11 : q11EdgeS003G019082P01AtanArgument = q11EdgeS003G019082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082P01AtanMagnitude = q11EdgeS003G019082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G019082P01AtanMagnitude = N3.frac (1263708548455681288903) (192151504087500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192151504087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192151504087499999999 rfl
  have hInt5 : (1 : Int) * 192151504087500000000 < (1263708548455681288903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071557044368181288902 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1263708548455681288903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1263708548455681288903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192151504087500000000 * (1263708548455681288903 : Int) = (192151504087500000000 : Int) * 1 * (1263708548455681288903 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082P01AtanMagnitude) = N3.frac (192151504087500000000) (1263708548455681288903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082P01AtanReduced = N3.frac (192151504087500000000) (1263708548455681288903) := rfl
  have hInt14 : (1263708548455681288903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1263708548455681288903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192151504087500000000 : Int) * 1263708548455681288903 = (192151504087500000000 : Int) * 1263708548455681288903 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082P01AtanMagnitude) = q11EdgeS003G019082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082P01AtanIndex_exact : atIdx q11EdgeS003G019082P01AtanReduced = q11EdgeS003G019082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G019082P01AtanReduced = N3.frac (192151504087500000000) (1263708548455681288903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1263708548455681288903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263708548455681288902 rfl
  have hInt12 : (1 : Int) * 1263708548455681288903 ≤ (192151504087500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273503484244318711097 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1263708548455681288903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263708548455681288902 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (192151504087500000000 : Int) * 8 < (3 : Int) * 1263708548455681288903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2253913612667043866708 rfl
  have hBridge25 : q11EdgeS003G019082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G019082P01AtanIndex]
theorem q11EdgeS003G019082P01AtanRatio_exact : (q11EdgeS003G019082P01AtanReduced - (q11EdgeS003G019082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082P01AtanReduced * ((q11EdgeS003G019082P01AtanIndex : Rat) / 4)) = q11EdgeS003G019082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G019082P01AtanReduced = N3.frac (192151504087500000000) (1263708548455681288903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G019082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G019082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1263708548455681288903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5054834193822725155612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192151504087500000000 : Int) * 4 - (1 : Int) * 1263708548455681288903) * (5054834193822725155612 : Int) = (-495102532105681288903 : Int) * 1263708548455681288903 * 4 := rfl
  have hBridge16 : (q11EdgeS003G019082P01AtanReduced - ((q11EdgeS003G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-495102532105681288903) (5054834193822725155612) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1263708548455681288903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1263708548455681288903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192151504087500000000 : Int) * (1 : Int) * (1263708548455681288903 : Int) = (48037876021875000000 : Int) * 1263708548455681288903 * 4 := rfl
  have hBridge22 : (q11EdgeS003G019082P01AtanReduced * ((q11EdgeS003G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (48037876021875000000) (1263708548455681288903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1263708548455681288903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1263708548455681288903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1263708548455681288903 + (48037876021875000000 : Int) * 1) * (1263708548455681288903 : Int) = (1311746424477556288903 : Int) * 1 * 1263708548455681288903 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082P01AtanReduced * ((q11EdgeS003G019082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1311746424477556288903) (1263708548455681288903) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5054834193822725155612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1263708548455681288903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5246985697910225155612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1311746424477556288903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-495102532105681288903 : Int) * 1263708548455681288903 * (5246985697910225155612 : Int) = (-495102532105681288903 : Int) * 5054834193822725155612 * (1311746424477556288903 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082P01AtanReduced - ((q11EdgeS003G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P01AtanReduced * ((q11EdgeS003G019082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-495102532105681288903) (5246985697910225155612) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082P01AtanRatio = N3.frac (-495102532105681288903) (5246985697910225155612) := rfl
  have hInt35 : (5246985697910225155612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5246985697910225155612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-495102532105681288903 : Int) * 5246985697910225155612 = (-495102532105681288903 : Int) * 5246985697910225155612 := rfl
  have hBridge38 : ((q11EdgeS003G019082P01AtanReduced - ((q11EdgeS003G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P01AtanReduced * ((q11EdgeS003G019082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082P01AtanDown_exact : rdn q11EdgeS003G019082P01AtanRatio = q11EdgeS003G019082P01AtanDown := by
  have hBridge1 : q11EdgeS003G019082P01AtanRatio = N3.frac (-495102532105681288903) (5246985697910225155612) := rfl
  have hInt2 : 0 < (5246985697910225155612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-103749280508 : Int) * 5246985697910225155612 ≤ (-495102532105681288903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2415164251824083041168 rfl
  have hInt4 : (-495102532105681288903 : Int) * 1099511627776 < ((-103749280508 : Int)+1) * 5246985697910225155612 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2831821446086142114443 rfl
  have hBridge5 : (rdn q11EdgeS003G019082P01AtanRatio) = N3.frac (-103749280508) 1099511627776 := root129_rdn_cert (-103749280508 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103749280508 : Int) * 274877906944 = (-25937320127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082P01AtanRatio) = q11EdgeS003G019082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082P01AtanUp_exact : rup q11EdgeS003G019082P01AtanRatio = q11EdgeS003G019082P01AtanUp := by
  have hBridge1 : q11EdgeS003G019082P01AtanRatio = N3.frac (-495102532105681288903) (5246985697910225155612) := rfl
  have hInt2 : 0 < (5246985697910225155612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-103749280507 : Int)-1) * 5246985697910225155612 < (-495102532105681288903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2415164251824083041167 rfl
  have hInt4 : (-495102532105681288903 : Int) * 1099511627776 ≤ (-103749280507 : Int) * 5246985697910225155612 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2831821446086142114444 rfl
  have hBridge5 : (rup q11EdgeS003G019082P01AtanRatio) = N3.frac (-103749280507) 1099511627776 := root129_rup_cert (-103749280507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P01AtanUp = N3.frac (-103749280507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103749280507 : Int) * 1099511627776 = (-103749280507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082P01AtanRatio) = q11EdgeS003G019082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082P01AtanH0 : Rat := ((8507806321954410899925242418267445899548548477392696127883021511095579319663587786382676626920966231223509670425991493 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G019082P01AtanH1 : Rat := ((37444590227124550283817997026792681898332351209780914442039944296243298798065077007994048061243 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G019082P01AtanH2 : Rat := ((297043815517507527623660998384347532213458912277705187759893914692675653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G019082P01AtanH3 : Rat := ((561304601176161919051758160667735300105295905599 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G019082P01AtanH4 : Rat := ((825081799806723243945335 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G019082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P01AtanP1 : Rat := ((672744575370479296129 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G019082P01AtanP2 : Rat := ((452585263690406498378461409210239274384641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G019082P01AtanP3 : Rat := ((304474281040338921259235870382183469032402580226268497288354689 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G019082P01AtanP4 : Rat := ((204833420909714782767711193848741965045809344892488380660134234132118365329216698881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G019082P01AtanP5 : Rat := ((137800572771588726506607514406442309164844060963041283676539921230440010965022322350483600535345821931649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G019082P01AtanP6 : Rat := ((92704587815031289095070141056407845546082596656292132632061787438358969567281800986469602909801106622525413249013292668286721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G019082P01AtanH6_exact : hsum (-q11EdgeS003G019082P01AtanDown ^ 2) 6 0 = q11EdgeS003G019082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge8 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (-672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082P01AtanH5_exact : hsum (-q11EdgeS003G019082P01AtanDown ^ 2) 5 1 = q11EdgeS003G019082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge8 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (-672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-672744575370479296129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH6)) = q11EdgeS003G019082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P01AtanDown ^ 2) 5 0 q11EdgeS003G019082P01AtanH6 q11EdgeS003G019082P01AtanH5 q11EdgeS003G019082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2a49493fab980675 : q11EdgeS003G019082P01AtanH4 = N3.frac (825081799806723243945335) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanH4_exact : hsum (-q11EdgeS003G019082P01AtanDown ^ 2) 4 2 = q11EdgeS003G019082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge8 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (-672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P01AtanH4 = N3.frac (825081799806723243945335) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2a49493fab980675
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-672744575370479296129 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-672744575370479296129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH5) = N3.frac (-672744575370479296129) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-672744575370479296129 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825081799806723243945335 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH5)) = N3.frac (825081799806723243945335) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825081799806723243945335 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825081799806723243945335 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH5)) = q11EdgeS003G019082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P01AtanDown ^ 2) 4 1 q11EdgeS003G019082P01AtanH5 q11EdgeS003G019082P01AtanH4 q11EdgeS003G019082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0235bdf4caa18439 : q11EdgeS003G019082P01AtanH3 = N3.frac (561304601176161919051758160667735300105295905599) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanH3_exact : hsum (-q11EdgeS003G019082P01AtanDown ^ 2) 3 3 = q11EdgeS003G019082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge8 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (-672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P01AtanH3 = N3.frac (561304601176161919051758160667735300105295905599) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0235bdf4caa18439
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P01AtanH4 = N3.frac (825081799806723243945335) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2a49493fab980675
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-672744575370479296129 : Int) * (825081799806723243945335 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-555069305056884835331869033466396271753108215 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH4) = N3.frac (-555069305056884835331869033466396271753108215) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-555069305056884835331869033466396271753108215 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561304601176161919051758160667735300105295905599 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH4)) = N3.frac (561304601176161919051758160667735300105295905599) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561304601176161919051758160667735300105295905599 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561304601176161919051758160667735300105295905599 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH4)) = q11EdgeS003G019082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P01AtanDown ^ 2) 3 2 q11EdgeS003G019082P01AtanH4 q11EdgeS003G019082P01AtanH3 q11EdgeS003G019082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3f4336b04fb62090 : q11EdgeS003G019082P01AtanH2 = N3.frac (297043815517507527623660998384347532213458912277705187759893914692675653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanH2_exact : hsum (-q11EdgeS003G019082P01AtanDown ^ 2) 2 4 = q11EdgeS003G019082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge8 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (-672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P01AtanH2 = N3.frac (297043815517507527623660998384347532213458912277705187759893914692675653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3f4336b04fb62090
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P01AtanH3 = N3.frac (561304601176161919051758160667735300105295905599) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0235bdf4caa18439
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-672744575370479296129 : Int) * (561304601176161919051758160667735300105295905599 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-377614625571753283921372980105226539165949015884935982116583150126271 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH3) = N3.frac (-377614625571753283921372980105226539165949015884935982116583150126271) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-377614625571753283921372980105226539165949015884935982116583150126271 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297043815517507527623660998384347532213458912277705187759893914692675653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH3)) = N3.frac (297043815517507527623660998384347532213458912277705187759893914692675653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297043815517507527623660998384347532213458912277705187759893914692675653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297043815517507527623660998384347532213458912277705187759893914692675653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH3)) = q11EdgeS003G019082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P01AtanDown ^ 2) 2 3 q11EdgeS003G019082P01AtanH3 q11EdgeS003G019082P01AtanH2 q11EdgeS003G019082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f3a18d8ecf1915f8 : q11EdgeS003G019082P01AtanH1 = N3.frac (37444590227124550283817997026792681898332351209780914442039944296243298798065077007994048061243) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanH1_exact : hsum (-q11EdgeS003G019082P01AtanDown ^ 2) 1 5 = q11EdgeS003G019082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge8 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (-672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P01AtanH1 = N3.frac (37444590227124550283817997026792681898332351209780914442039944296243298798065077007994048061243) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f3a18d8ecf1915f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P01AtanH2 = N3.frac (297043815517507527623660998384347532213458912277705187759893914692675653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3f4336b04fb62090
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-672744575370479296129 : Int) * (297043815517507527623660998384347532213458912277705187759893914692675653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-199834615536752590422879295012626517898784705165587469715931207825667621561385322275135447237 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH2) = N3.frac (-199834615536752590422879295012626517898784705165587469715931207825667621561385322275135447237) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-199834615536752590422879295012626517898784705165587469715931207825667621561385322275135447237 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37444590227124550283817997026792681898332351209780914442039944296243298798065077007994048061243 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH2)) = N3.frac (37444590227124550283817997026792681898332351209780914442039944296243298798065077007994048061243) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37444590227124550283817997026792681898332351209780914442039944296243298798065077007994048061243 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37444590227124550283817997026792681898332351209780914442039944296243298798065077007994048061243 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH2)) = q11EdgeS003G019082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P01AtanDown ^ 2) 1 4 q11EdgeS003G019082P01AtanH2 q11EdgeS003G019082P01AtanH1 q11EdgeS003G019082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3760785ef5b551bd : q11EdgeS003G019082P01AtanH0 = N3.frac (8507806321954410899925242418267445899548548477392696127883021511095579319663587786382676626920966231223509670425991493) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanH0_exact : hsum (-q11EdgeS003G019082P01AtanDown ^ 2) 0 6 = q11EdgeS003G019082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge8 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (-672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P01AtanH0 = N3.frac (8507806321954410899925242418267445899548548477392696127883021511095579319663587786382676626920966231223509670425991493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3760785ef5b551bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P01AtanH1 = N3.frac (37444590227124550283817997026792681898332351209780914442039944296243298798065077007994048061243) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f3a18d8ecf1915f8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-672744575370479296129 : Int) * (37444590227124550283817997026792681898332351209780914442039944296243298798065077007994048061243 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-25190644952268504483937203419905465114032558367477166144530779261384801476276886651725408902548312238675703724828347 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH1) = N3.frac (-25190644952268504483937203419905465114032558367477166144530779261384801476276886651725408902548312238675703724828347) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-25190644952268504483937203419905465114032558367477166144530779261384801476276886651725408902548312238675703724828347 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8507806321954410899925242418267445899548548477392696127883021511095579319663587786382676626920966231223509670425991493 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH1)) = N3.frac (8507806321954410899925242418267445899548548477392696127883021511095579319663587786382676626920966231223509670425991493) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8507806321954410899925242418267445899548548477392696127883021511095579319663587786382676626920966231223509670425991493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8507806321954410899925242418267445899548548477392696127883021511095579319663587786382676626920966231223509670425991493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P01AtanDown ^ 2)) * q11EdgeS003G019082P01AtanH1)) = q11EdgeS003G019082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P01AtanDown ^ 2) 0 5 q11EdgeS003G019082P01AtanH1 q11EdgeS003G019082P01AtanH0 q11EdgeS003G019082P01AtanH1_exact hBridge33
theorem q11EdgeS003G019082P01AtanP0_exact : (q11EdgeS003G019082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G019082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d921a2a7a1e17c1 : q11EdgeS003G019082P01AtanP1 = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanP1_exact : (q11EdgeS003G019082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G019082P01AtanP1 = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1d921a2a7a1e17c1
  have hBridge2 : q11EdgeS003G019082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge10 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (672744575370479296129 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P01AtanP0 * (q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (672744575370479296129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (672744575370479296129 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P01AtanP0 * (q11EdgeS003G019082P01AtanDown ^ 2)) = q11EdgeS003G019082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01AtanDown ^ 2) 0 q11EdgeS003G019082P01AtanP0 q11EdgeS003G019082P01AtanP1 q11EdgeS003G019082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8ffa96ea4053b31f : q11EdgeS003G019082P01AtanP2 = N3.frac (452585263690406498378461409210239274384641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanP2_exact : (q11EdgeS003G019082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G019082P01AtanP2 = N3.frac (452585263690406498378461409210239274384641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8ffa96ea4053b31f
  have hBridge2 : q11EdgeS003G019082P01AtanP1 = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1d921a2a7a1e17c1
  have hBridge3 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge10 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (672744575370479296129 : Int) * (672744575370479296129 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (452585263690406498378461409210239274384641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P01AtanP1 * (q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (452585263690406498378461409210239274384641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452585263690406498378461409210239274384641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (452585263690406498378461409210239274384641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P01AtanP1 * (q11EdgeS003G019082P01AtanDown ^ 2)) = q11EdgeS003G019082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01AtanDown ^ 2) 1 q11EdgeS003G019082P01AtanP1 q11EdgeS003G019082P01AtanP2 q11EdgeS003G019082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fc08d9a8c0d42d6d : q11EdgeS003G019082P01AtanP3 = N3.frac (304474281040338921259235870382183469032402580226268497288354689) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanP3_exact : (q11EdgeS003G019082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G019082P01AtanP3 = N3.frac (304474281040338921259235870382183469032402580226268497288354689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fc08d9a8c0d42d6d
  have hBridge2 : q11EdgeS003G019082P01AtanP2 = N3.frac (452585263690406498378461409210239274384641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8ffa96ea4053b31f
  have hBridge3 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge10 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (452585263690406498378461409210239274384641 : Int) * (672744575370479296129 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (304474281040338921259235870382183469032402580226268497288354689 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P01AtanP2 * (q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (304474281040338921259235870382183469032402580226268497288354689) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304474281040338921259235870382183469032402580226268497288354689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (304474281040338921259235870382183469032402580226268497288354689 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P01AtanP2 * (q11EdgeS003G019082P01AtanDown ^ 2)) = q11EdgeS003G019082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01AtanDown ^ 2) 2 q11EdgeS003G019082P01AtanP2 q11EdgeS003G019082P01AtanP3 q11EdgeS003G019082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_10ed26997fdbf5a2 : q11EdgeS003G019082P01AtanP4 = N3.frac (204833420909714782767711193848741965045809344892488380660134234132118365329216698881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanP4_exact : (q11EdgeS003G019082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G019082P01AtanP4 = N3.frac (204833420909714782767711193848741965045809344892488380660134234132118365329216698881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_10ed26997fdbf5a2
  have hBridge2 : q11EdgeS003G019082P01AtanP3 = N3.frac (304474281040338921259235870382183469032402580226268497288354689) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fc08d9a8c0d42d6d
  have hBridge3 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge10 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304474281040338921259235870382183469032402580226268497288354689 : Int) * (672744575370479296129 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (204833420909714782767711193848741965045809344892488380660134234132118365329216698881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P01AtanP3 * (q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (204833420909714782767711193848741965045809344892488380660134234132118365329216698881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204833420909714782767711193848741965045809344892488380660134234132118365329216698881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (204833420909714782767711193848741965045809344892488380660134234132118365329216698881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P01AtanP3 * (q11EdgeS003G019082P01AtanDown ^ 2)) = q11EdgeS003G019082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01AtanDown ^ 2) 3 q11EdgeS003G019082P01AtanP3 q11EdgeS003G019082P01AtanP4 q11EdgeS003G019082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9448def5bc12bc4 : q11EdgeS003G019082P01AtanP5 = N3.frac (137800572771588726506607514406442309164844060963041283676539921230440010965022322350483600535345821931649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanP5_exact : (q11EdgeS003G019082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G019082P01AtanP5 = N3.frac (137800572771588726506607514406442309164844060963041283676539921230440010965022322350483600535345821931649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c9448def5bc12bc4
  have hBridge2 : q11EdgeS003G019082P01AtanP4 = N3.frac (204833420909714782767711193848741965045809344892488380660134234132118365329216698881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_10ed26997fdbf5a2
  have hBridge3 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge10 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204833420909714782767711193848741965045809344892488380660134234132118365329216698881 : Int) * (672744575370479296129 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (137800572771588726506607514406442309164844060963041283676539921230440010965022322350483600535345821931649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P01AtanP4 * (q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (137800572771588726506607514406442309164844060963041283676539921230440010965022322350483600535345821931649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137800572771588726506607514406442309164844060963041283676539921230440010965022322350483600535345821931649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (137800572771588726506607514406442309164844060963041283676539921230440010965022322350483600535345821931649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P01AtanP4 * (q11EdgeS003G019082P01AtanDown ^ 2)) = q11EdgeS003G019082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01AtanDown ^ 2) 4 q11EdgeS003G019082P01AtanP4 q11EdgeS003G019082P01AtanP5 q11EdgeS003G019082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_95b3221d4ea4c03b : q11EdgeS003G019082P01AtanP6 = N3.frac (92704587815031289095070141056407845546082596656292132632061787438358969567281800986469602909801106622525413249013292668286721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanP6_exact : (q11EdgeS003G019082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G019082P01AtanP6 = N3.frac (92704587815031289095070141056407845546082596656292132632061787438358969567281800986469602909801106622525413249013292668286721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_95b3221d4ea4c03b
  have hBridge2 : q11EdgeS003G019082P01AtanP5 = N3.frac (137800572771588726506607514406442309164844060963041283676539921230440010965022322350483600535345821931649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c9448def5bc12bc4
  have hBridge3 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25937320127 : Int) * (-25937320127 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (672744575370479296129 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P01AtanDown ^ 2) = (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanDown) := pow_two q11EdgeS003G019082P01AtanDown
  have hBridge10 : (q11EdgeS003G019082P01AtanDown ^ 2) = N3.frac (672744575370479296129) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137800572771588726506607514406442309164844060963041283676539921230440010965022322350483600535345821931649 : Int) * (672744575370479296129 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (92704587815031289095070141056407845546082596656292132632061787438358969567281800986469602909801106622525413249013292668286721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P01AtanP5 * (q11EdgeS003G019082P01AtanDown ^ 2)) = N3.frac (92704587815031289095070141056407845546082596656292132632061787438358969567281800986469602909801106622525413249013292668286721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92704587815031289095070141056407845546082596656292132632061787438358969567281800986469602909801106622525413249013292668286721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (92704587815031289095070141056407845546082596656292132632061787438358969567281800986469602909801106622525413249013292668286721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P01AtanP5 * (q11EdgeS003G019082P01AtanDown ^ 2)) = q11EdgeS003G019082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P01AtanDown ^ 2) 5 q11EdgeS003G019082P01AtanP5 q11EdgeS003G019082P01AtanP6 q11EdgeS003G019082P01AtanP5_exact hBridge19
def q11EdgeS003G019082P01AtanSeries : QI := ⟨((-216753300792863819739358093562538801652513619920692147913967049104415247374997628676458582408560056366980097596798398000405990401362188917221957086478903 : Rat) / (45045 * 2 ^ 494)), ((-216753300790751767673460972023358049426813782671650322718067807969778883254867857756500895322911215046948856140596601543466773671495167920585679541370313 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G019082P01AtanShifted : QI := ⟨((33154879828366212976661824445596691607330189093033921089268285646524336004939582445199565897256455910897055202664785568504365010159366138327606730008979308143306840441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((33154879828567633958117143877576543871725959290732209083177329784933156351791013365307336857586857234828619974517510834069631100916827374121945530810567269847105562247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G019082P01AtanPositive : QI := ⟨((311976472394299630342064850379775189230617016056487594218630644891446660689735746089428865318326705412971182239357739600958284368785239038552001266718518368429902371193 : Rat) / (4295825958251953125 * 2 ^ 494)), ((311976472394501051324618757026200227979876724123061141401933795305920665610731323300523549325337859411577115670683082021530537991670542159723882677398805867724496725639 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G019082P01AtanValue : QI := ⟨((1561194935093 : Rat) / 1099511627776), ((1561194935095 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6066374b5ee00946 : q11EdgeS003G019082P01AtanSeries.lo = N3.frac (-216753300792863819739358093562538801652513619920692147913967049104415247374997628676458582408560056366980097596798398000405990401362188917221957086478903) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0e6b77e636f27b0 : q11EdgeS003G019082P01AtanSeries.hi = N3.frac (-216753300790751767673460972023358049426813782671650322718067807969778883254867857756500895322911215046948856140596601543466773671495167920585679541370313) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanSeries_exact : atser q11EdgeS003G019082P01AtanRatio = q11EdgeS003G019082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082P01AtanRatio q11EdgeS003G019082P01AtanDown q11EdgeS003G019082P01AtanUp q11EdgeS003G019082P01AtanH0 q11EdgeS003G019082P01AtanP6 q11EdgeS003G019082P01AtanSeries
    q11EdgeS003G019082P01AtanDown_exact q11EdgeS003G019082P01AtanUp_exact q11EdgeS003G019082P01AtanH0_exact q11EdgeS003G019082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P01AtanDown = N3.frac (-25937320127) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G019082P01AtanUp = N3.frac (-103749280507) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082P01AtanH0 = N3.frac (8507806321954410899925242418267445899548548477392696127883021511095579319663587786382676626920966231223509670425991493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3760785ef5b551bd
  have hBridge7 : q11EdgeS003G019082P01AtanP6 = N3.frac (92704587815031289095070141056407845546082596656292132632061787438358969567281800986469602909801106622525413249013292668286721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_95b3221d4ea4c03b
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-25937320127 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25937320126 rfl
  have hBridge11 : q11EdgeS003G019082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-25937320127 : Int) * (8507806321954410899925242418267445899548548477392696127883021511095579319663587786382676626920966231223509670425991493 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-220669696151045983811059172970682376999244186636312781760535259741313323308635342360774774999569647467400873210319205815319679611 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanH0) = N3.frac (-220669696151045983811059172970682376999244186636312781760535259741313323308635342360774774999569647467400873210319205815319679611) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G019082P01AtanDown) = N3.frac (25937320127) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-25937320127) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (25937320127 : Int) * (92704587815031289095070141056407845546082596656292132632061787438358969567281800986469602909801106622525413249013292668286721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2404508571400050007780318386099096254603115440257668832909329684832543873208438737407166486226082008367301392632624938815694703200133567 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G019082P01AtanDown) * q11EdgeS003G019082P01AtanP6) = N3.frac (2404508571400050007780318386099096254603115440257668832909329684832543873208438737407166486226082008367301392632624938815694703200133567) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2404508571400050007780318386099096254603115440257668832909329684832543873208438737407166486226082008367301392632624938815694703200133567 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2404508571400050007780318386099096254603115440257668832909329684832543873208438737407166486226082008367301392632624938815694703200133567 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G019082P01AtanDown) * q11EdgeS003G019082P01AtanP6) / (13 : Rat)) = N3.frac (2404508571400050007780318386099096254603115440257668832909329684832543873208438737407166486226082008367301392632624938815694703200133567) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-220669696151045983811059172970682376999244186636312781760535259741313323308635342360774774999569647467400873210319205815319679611 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2404508571400050007780318386099096254603115440257668832909329684832543873208438737407166486226082008367301392632624938815694703200133567 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-216753300792863819739358093562538801652513619920692147913967049104415247374997628676458582408560056366980097596798398000405990401362188917221957086478903 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanH0) - (((-q11EdgeS003G019082P01AtanDown) * q11EdgeS003G019082P01AtanP6) / (13 : Rat))) = N3.frac (-216753300792863819739358093562538801652513619920692147913967049104415247374997628676458582408560056366980097596798398000405990401362188917221957086478903) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-220669696151045983811059172970682376999244186636312781760535259741313323308635342360774774999569647467400873210319205815319679611 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2404508571400050007780318386099096254603115440257668832909329684832543873208438737407166486226082008367301392632624938815694703200133567 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-216753300792847156494958291215984884046097953183647748323966063459403185720281739147417247928109824703230550848480412601755046310536196152928780160859593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanH0) + (((-q11EdgeS003G019082P01AtanDown) * q11EdgeS003G019082P01AtanP6) / (13 : Rat))) = N3.frac (-216753300792847156494958291215984884046097953183647748323966063459403185720281739147417247928109824703230550848480412601755046310536196152928780160859593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-103749280507 : Int) * 274877906944 - (-25937320127 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G019082P01AtanUp - q11EdgeS003G019082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-216753300792847156494958291215984884046097953183647748323966063459403185720281739147417247928109824703230550848480412601755046310536196152928780160859593 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-216753300790751767673460972023358049426813782671650322718067807969778883254867857756500895322911215046948856140596601543466773671495167920585679541370313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanH0) + (((-q11EdgeS003G019082P01AtanDown) * q11EdgeS003G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P01AtanUp - q11EdgeS003G019082P01AtanDown)) = N3.frac (-216753300790751767673460972023358049426813782671650322718067807969778883254867857756500895322911215046948856140596601543466773671495167920585679541370313) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G019082P01AtanSeries.lo = N3.frac (-216753300792863819739358093562538801652513619920692147913967049104415247374997628676458582408560056366980097596798398000405990401362188917221957086478903) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6066374b5ee00946
  have hBridge53 : q11EdgeS003G019082P01AtanSeries.hi = N3.frac (-216753300790751767673460972023358049426813782671650322718067807969778883254867857756500895322911215046948856140596601543466773671495167920585679541370313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a0e6b77e636f27b0
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-216753300792863819739358093562538801652513619920692147913967049104415247374997628676458582408560056366980097596798398000405990401362188917221957086478903 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-216753300792863819739358093562538801652513619920692147913967049104415247374997628676458582408560056366980097596798398000405990401362188917221957086478903 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanH0) - (((-q11EdgeS003G019082P01AtanDown) * q11EdgeS003G019082P01AtanP6) / (13 : Rat))) = q11EdgeS003G019082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-216753300790751767673460972023358049426813782671650322718067807969778883254867857756500895322911215046948856140596601543466773671495167920585679541370313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-216753300790751767673460972023358049426813782671650322718067807969778883254867857756500895322911215046948856140596601543466773671495167920585679541370313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G019082P01AtanDown * q11EdgeS003G019082P01AtanH0) + (((-q11EdgeS003G019082P01AtanDown) * q11EdgeS003G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P01AtanUp - q11EdgeS003G019082P01AtanDown)) = q11EdgeS003G019082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_54198f8bb60534bf : q11EdgeS003G019082P01AtanShifted.lo = N3.frac (33154879828366212976661824445596691607330189093033921089268285646524336004939582445199565897256455910897055202664785568504365010159366138327606730008979308143306840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_491e757ea126899e : q11EdgeS003G019082P01AtanShifted.hi = N3.frac (33154879828567633958117143877576543871725959290732209083177329784933156351791013365307336857586857234828619974517510834069631100916827374121945530810567269847105562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanShifted_exact : atanS q11EdgeS003G019082P01AtanReduced = q11EdgeS003G019082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082P01AtanReduced q11EdgeS003G019082P01AtanRatio q11EdgeS003G019082P01AtanIndex q11EdgeS003G019082P01AtanSeries q11EdgeS003G019082P01AtanShifted
    q11EdgeS003G019082P01AtanIndex_exact q11EdgeS003G019082P01AtanRatio_exact q11EdgeS003G019082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G019082P01AtanSeries.lo = N3.frac (-216753300792863819739358093562538801652513619920692147913967049104415247374997628676458582408560056366980097596798398000405990401362188917221957086478903) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6066374b5ee00946
  have hBridge9 : q11EdgeS003G019082P01AtanSeries.hi = N3.frac (-216753300790751767673460972023358049426813782671650322718067807969778883254867857756500895322911215046948856140596601543466773671495167920585679541370313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a0e6b77e636f27b0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-216753300792863819739358093562538801652513619920692147913967049104415247374997628676458582408560056366980097596798398000405990401362188917221957086478903 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (33154879828366212976661824445596691607330189093033921089268285646524336004939582445199565897256455910897055202664785568504365010159366138327606730008979308143306840441 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G019082P01AtanSeries.lo) = N3.frac (33154879828366212976661824445596691607330189093033921089268285646524336004939582445199565897256455910897055202664785568504365010159366138327606730008979308143306840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-216753300790751767673460972023358049426813782671650322718067807969778883254867857756500895322911215046948856140596601543466773671495167920585679541370313 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (33154879828567633958117143877576543871725959290732209083177329784933156351791013365307336857586857234828619974517510834069631100916827374121945530810567269847105562247 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G019082P01AtanSeries.hi) = N3.frac (33154879828567633958117143877576543871725959290732209083177329784933156351791013365307336857586857234828619974517510834069631100916827374121945530810567269847105562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G019082P01AtanShifted.lo = N3.frac (33154879828366212976661824445596691607330189093033921089268285646524336004939582445199565897256455910897055202664785568504365010159366138327606730008979308143306840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54198f8bb60534bf
  have hBridge21 : q11EdgeS003G019082P01AtanShifted.hi = N3.frac (33154879828567633958117143877576543871725959290732209083177329784933156351791013365307336857586857234828619974517510834069631100916827374121945530810567269847105562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_491e757ea126899e
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (33154879828366212976661824445596691607330189093033921089268285646524336004939582445199565897256455910897055202664785568504365010159366138327606730008979308143306840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (33154879828366212976661824445596691607330189093033921089268285646524336004939582445199565897256455910897055202664785568504365010159366138327606730008979308143306840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G019082P01AtanSeries.lo) = q11EdgeS003G019082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (33154879828567633958117143877576543871725959290732209083177329784933156351791013365307336857586857234828619974517510834069631100916827374121945530810567269847105562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (33154879828567633958117143877576543871725959290732209083177329784933156351791013365307336857586857234828619974517510834069631100916827374121945530810567269847105562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G019082P01AtanSeries.hi) = q11EdgeS003G019082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G019082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1063f79f54d93e93 : q11EdgeS003G019082P01AtanPositive.lo = N3.frac (311976472394299630342064850379775189230617016056487594218630644891446660689735746089428865318326705412971182239357739600958284368785239038552001266718518368429902371193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f0bcd9c7db2a6e3 : q11EdgeS003G019082P01AtanPositive.hi = N3.frac (311976472394501051324618757026200227979876724123061141401933795305920665610731323300523549325337859411577115670683082021530537991670542159723882677398805867724496725639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P01AtanPositive_exact : atanP q11EdgeS003G019082P01AtanMagnitude = q11EdgeS003G019082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082P01AtanMagnitude q11EdgeS003G019082P01AtanReduced q11EdgeS003G019082P01AtanShifted q11EdgeS003G019082P01AtanPositive
    q11EdgeS003G019082P01AtanReduced_exact q11EdgeS003G019082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P01AtanMagnitude = N3.frac (1263708548455681288903) (192151504087500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192151504087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192151504087499999999 rfl
  have hInt7 : (1 : Int) * 192151504087500000000 < (1263708548455681288903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071557044368181288902 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082P01AtanShifted.lo = N3.frac (33154879828366212976661824445596691607330189093033921089268285646524336004939582445199565897256455910897055202664785568504365010159366138327606730008979308143306840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54198f8bb60534bf
  have hBridge24 : q11EdgeS003G019082P01AtanShifted.hi = N3.frac (33154879828567633958117143877576543871725959290732209083177329784933156351791013365307336857586857234828619974517510834069631100916827374121945530810567269847105562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_491e757ea126899e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (33154879828567633958117143877576543871725959290732209083177329784933156351791013365307336857586857234828619974517510834069631100916827374121945530810567269847105562247 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (311976472394299630342064850379775189230617016056487594218630644891446660689735746089428865318326705412971182239357739600958284368785239038552001266718518368429902371193 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P01AtanShifted.hi) = N3.frac (311976472394299630342064850379775189230617016056487594218630644891446660689735746089428865318326705412971182239357739600958284368785239038552001266718518368429902371193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (33154879828366212976661824445596691607330189093033921089268285646524336004939582445199565897256455910897055202664785568504365010159366138327606730008979308143306840441 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (311976472394501051324618757026200227979876724123061141401933795305920665610731323300523549325337859411577115670683082021530537991670542159723882677398805867724496725639 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P01AtanShifted.lo) = N3.frac (311976472394501051324618757026200227979876724123061141401933795305920665610731323300523549325337859411577115670683082021530537991670542159723882677398805867724496725639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082P01AtanPositive.lo = N3.frac (311976472394299630342064850379775189230617016056487594218630644891446660689735746089428865318326705412971182239357739600958284368785239038552001266718518368429902371193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1063f79f54d93e93
  have hBridge46 : q11EdgeS003G019082P01AtanPositive.hi = N3.frac (311976472394501051324618757026200227979876724123061141401933795305920665610731323300523549325337859411577115670683082021530537991670542159723882677398805867724496725639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f0bcd9c7db2a6e3
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (311976472394299630342064850379775189230617016056487594218630644891446660689735746089428865318326705412971182239357739600958284368785239038552001266718518368429902371193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (311976472394299630342064850379775189230617016056487594218630644891446660689735746089428865318326705412971182239357739600958284368785239038552001266718518368429902371193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P01AtanShifted.hi) = q11EdgeS003G019082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (311976472394501051324618757026200227979876724123061141401933795305920665610731323300523549325337859411577115670683082021530537991670542159723882677398805867724496725639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (311976472394501051324618757026200227979876724123061141401933795305920665610731323300523549325337859411577115670683082021530537991670542159723882677398805867724496725639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P01AtanShifted.lo) = q11EdgeS003G019082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082P01AtanValue_exact : atanI q11EdgeS003G019082P01AtanArgument = q11EdgeS003G019082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082P01AtanArgument q11EdgeS003G019082P01AtanMagnitude q11EdgeS003G019082P01AtanPositive q11EdgeS003G019082P01AtanValue
    q11EdgeS003G019082P01AtanMagnitude_exact q11EdgeS003G019082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P01AtanArgument = N3.frac (1263708548455681288903) (192151504087500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192151504087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192151504087499999999 rfl
  have hInt7 : (0 : Int) * 192151504087500000000 ≤ (1263708548455681288903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1263708548455681288903 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P01AtanPositive.lo = N3.frac (311976472394299630342064850379775189230617016056487594218630644891446660689735746089428865318326705412971182239357739600958284368785239038552001266718518368429902371193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1063f79f54d93e93
  have hBridge10 : q11EdgeS003G019082P01AtanPositive.hi = N3.frac (311976472394501051324618757026200227979876724123061141401933795305920665610731323300523549325337859411577115670683082021530537991670542159723882677398805867724496725639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f0bcd9c7db2a6e3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1561194935093 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (311976472394299630342064850379775189230617016056487594218630644891446660689735746089428865318326705412971182239357739600958284368785239038552001266718518368429902371193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120197412191541699001507079957432049446648950869684233669055749412390871954333325092876488792730852218096237401703809911725820577311872065557618171317645503177601056768 rfl
  have hInt13 : (311976472394299630342064850379775189230617016056487594218630644891446660689735746089428865318326705412971182239357739600958284368785239038552001266718518368429902371193 : Int) * 1099511627776 < ((1561194935093 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 99520030697495597971280493817619788432172304343352681159773508784991737381817209841997243101792578783301269023864567163782701398428035452601508356682354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G019082P01AtanPositive.lo) = N3.frac (1561194935093) 1099511627776 := root129_rdn_cert (1561194935093 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1561194935095 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (311976472394501051324618757026200227979876724123061141401933795305920665610731323300523549325337859411577115670683082021530537991670542159723882677398805867724496725639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 121944681698591596507459152544796942816666333992634079527508712736689640485589169567190886493628523065123084860118003155550179108440663084916551508381535917718963748863 rfl
  have hInt17 : (311976472394501051324618757026200227979876724123061141401933795305920665610731323300523549325337859411577115670683082021530537991670542159723882677398805867724496725639 : Int) * 1099511627776 ≤ (1561194935095 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 97772761190445700465328421230254895062154921220402835301320545460692968850561365367682845400894907936274421565450373919958342867299244433242575019618464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G019082P01AtanPositive.hi) = N3.frac (1561194935095) 1099511627776 := root129_rup_cert (1561194935095 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082P01AtanValue.lo = N3.frac (1561194935093) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G019082P01AtanValue.hi = N3.frac (1561194935095) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1561194935093 : Int) * 1099511627776 = (1561194935093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082P01AtanPositive.lo) = q11EdgeS003G019082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1561194935095 : Int) * 1099511627776 = (1561194935095 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082P01AtanPositive.hi) = q11EdgeS003G019082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082P01 : EV := ⟨⟨((-188853373753 : Rat) / 1099511627776), ((-188853373749 : Rat) / 1099511627776)⟩, ⟨((767040367879 : Rat) / 1099511627776), ((95880045985 : Rat) / 137438953472)⟩, ⟨((1561194935093 : Rat) / 1099511627776), ((1561194935095 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G019082P01AtU_exact : edge q11EdgeS003G019082P01U q11EdgeS003G019082Y = q11EdgeS003G019082P01 := by
  refine q11Edge082_exact q11EdgeS003G019082P01U q11EdgeS003G019082Y q11EdgeS003G019082P01LogArgument q11EdgeS003G019082P01AtanArgument q11EdgeS003G019082P01LogValue q11EdgeS003G019082P01AtanValue q11EdgeS003G019082P01
    q11EdgeS003G019082P01LogArgument_exact q11EdgeS003G019082P01AtanArgument_exact q11EdgeS003G019082P01LogValue_exact q11EdgeS003G019082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P01U = N3.frac (1263708548455681288903) (636265140031071422500) := rfl
  have hBridge5 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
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
  have hInt17 : 0 < (636265140031071422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636265140031071422499 rfl
  have hInt18 : (0 : Int) * 636265140031071422500 ≤ (1263708548455681288903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1263708548455681288903 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082P01LogValue.lo = N3.frac (767040367879) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G019082P01LogValue.hi = N3.frac (95880045985) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (767040367879 : Int) * (1099511627776 : Int) = (767040367879 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.lo) = N3.frac (767040367879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (95880045985 : Int) * (137438953472 : Int) = (95880045985 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.hi) = N3.frac (95880045985) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082P01AtanValue.lo = N3.frac (1561194935093) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G019082P01AtanValue.hi = N3.frac (1561194935095) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((767040367879 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-332471259897 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.lo) - (1 : Rat)) = N3.frac (-332471259897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1263708548455681288903 : Int) * (-332471259897 : Int) * (699580919812687918970290831360000 : Int) = (-420146773247669431789069255022991 : Int) * 636265140031071422500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.lo) - (1 : Rat))) = N3.frac (-420146773247669431789069255022991) (699580919812687918970290831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (1561194935093 : Int) * (4372380748829299493564317696 : Int) = (1874912218449418041828984375 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082P01AtanValue.lo) = N3.frac (1874912218449418041828984375) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-420146773247669431789069255022991 : Int) * 4372380748829299493564317696 + (1874912218449418041828984375 : Int) * 699580919812687918970290831360000) * (699580919812687918970290831360000 : Int) = (-120160818295762545096431755022991 : Int) * 699580919812687918970290831360000 * 4372380748829299493564317696 := rfl
  have hBridge57 : ((q11EdgeS003G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P01AtanValue.lo)) = N3.frac (-120160818295762545096431755022991) (699580919812687918970290831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((95880045985 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-41558907487 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.hi) - (1 : Rat)) = N3.frac (-41558907487) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (87447614976585989871286353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1263708548455681288903 : Int) * (-41558907487 : Int) * (87447614976585989871286353920000 : Int) = (-52518346655800715405076696716761 : Int) * 636265140031071422500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.hi) - (1 : Rat))) = N3.frac (-52518346655800715405076696716761) (87447614976585989871286353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (1561194935095 : Int) * (4372380748829299493564317696 : Int) = (1874912218451819935630078125 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082P01AtanValue.hi) = N3.frac (1874912218451819935630078125) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (87447614976585989871286353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (87447614976585989871286353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52518346655800715405076696716761 : Int) * 4372380748829299493564317696 + (1874912218451819935630078125 : Int) * 87447614976585989871286353920000) * (87447614976585989871286353920000 : Int) = (-15020102286764316692475134216761 : Int) * 87447614976585989871286353920000 * 4372380748829299493564317696 := rfl
  have hBridge77 : ((q11EdgeS003G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P01AtanValue.hi)) = N3.frac (-15020102286764316692475134216761) (87447614976585989871286353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (699580919812687918970290831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-188853373753 : Int) * 699580919812687918970290831360000 ≤ (-120160818295762545096431755022991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583036150693827423313874579881984 rfl
  have hInt80 : (-120160818295762545096431755022991 : Int) * 1099511627776 < ((-188853373753 : Int)+1) * 699580919812687918970290831360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116544769118860495656416251478015 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P01AtanValue.lo))) = N3.frac (-188853373753) 1099511627776 := root129_rdn_cert (-188853373753 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (87447614976585989871286353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-188853373749 : Int)-1) * 87447614976585989871286353920000 < (-15020102286764316692475134216761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37037657560052957053575667646463 rfl
  have hInt84 : (-15020102286764316692475134216761 : Int) * 1099511627776 ≤ (-188853373749 : Int) * 87447614976585989871286353920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50409957416533032817710686273536 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P01AtanValue.hi))) = N3.frac (-188853373749) 1099511627776 := root129_rup_cert (-188853373749 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082P01.g.lo = N3.frac (-188853373753) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-188853373753 : Int) * 1099511627776 = (-188853373753 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P01AtanValue.lo))) = q11EdgeS003G019082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082P01.g.hi = N3.frac (-188853373749) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-188853373749 : Int) * 1099511627776 = (-188853373749 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P01AtanValue.hi))) = q11EdgeS003G019082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082P01.l.lo = N3.frac (767040367879) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (767040367879 : Int) * 1099511627776 = (767040367879 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.lo) = q11EdgeS003G019082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082P01.l.hi = N3.frac (95880045985) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (95880045985 : Int) * 137438953472 = (95880045985 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P01LogValue.hi) = q11EdgeS003G019082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082P01.a.lo = N3.frac (1561194935093) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1561194935093 : Int) * 1099511627776 = (1561194935093 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G019082P01AtanValue.lo = q11EdgeS003G019082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082P01.a.hi = N3.frac (1561194935095) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1561194935095 : Int) * 1099511627776 = (1561194935095 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G019082P01AtanValue.hi = q11EdgeS003G019082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082P01_exact : edge (q11EdgeS003G019082X - pinnedEdge 1) q11EdgeS003G019082Y = q11EdgeS003G019082P01 := by
  rw [q11EdgeS003G019082P01U_exact]
  exact q11EdgeS003G019082P01AtU_exact

end Li2Lean.P0.Q11Data
end
