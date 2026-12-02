/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G029.Coordinates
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
def q11EdgeS000G029082P01U : Rat := ((5077827585815607785567 : Rat) / 2501280301188865602500)
def q11EdgeS000G029082P01LogArgument : Rat := ((25801118059931288915026595991267505453511489 : Rat) / 6256403145115462223175162920807688006250000)
def q11EdgeS000G029082P01AtanArgument : Rat := ((5077827585815607785567 : Rat) / 129557202275000000000)
theorem q11EdgeS000G029082P01U_exact : q11EdgeS000G029082X - pinnedEdge 1 = q11EdgeS000G029082P01U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 32 - (12 : Int) * 5002560602377731205000) * (2501280301188865602500 : Int) = (5077827585815607785567 : Int) * 5002560602377731205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G029082X - pinnedEdge 1) = N3.frac (5077827585815607785567) (2501280301188865602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082P01U = N3.frac (5077827585815607785567) (2501280301188865602500) := rfl
  have hInt9 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5077827585815607785567 : Int) * 2501280301188865602500 = (5077827585815607785567 : Int) * 2501280301188865602500 := rfl
  have hBridge12 : (q11EdgeS000G029082X - pinnedEdge 1) = q11EdgeS000G029082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082P01LogArgument_exact : q11EdgeS000G029082P01U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082P01LogArgument := by
  have hBridge1 : q11EdgeS000G029082P01U = N3.frac (5077827585815607785567) (2501280301188865602500) := rfl
  have hInt2 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5077827585815607785567 : Int) * (5077827585815607785567 : Int) * (6256403145115462223175162920807688006250000 : Int) = (25784332991269963649850970991267505453511489 : Int) * 2501280301188865602500 * 2501280301188865602500 := rfl
  have hBridge6 : (q11EdgeS000G029082P01U * q11EdgeS000G029082P01U) = N3.frac (25784332991269963649850970991267505453511489) (6256403145115462223175162920807688006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01U ^ 2) = (q11EdgeS000G029082P01U * q11EdgeS000G029082P01U) := pow_two q11EdgeS000G029082P01U
  have hBridge8 : (q11EdgeS000G029082P01U ^ 2) = N3.frac (25784332991269963649850970991267505453511489) (6256403145115462223175162920807688006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt10 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51822880910000000 : Int) * (51822880910000000 : Int) * (1001024503218473955708026067329230081 : Int) = (2685610985812042428100000000000000 : Int) * 1000512120475546241 * 1000512120475546241 := rfl
  have hBridge14 : (q11EdgeS000G029082Y * q11EdgeS000G029082Y) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G029082Y ^ 2) = (q11EdgeS000G029082Y * q11EdgeS000G029082Y) := pow_two q11EdgeS000G029082Y
  have hBridge16 : (q11EdgeS000G029082Y ^ 2) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := hBridge15.trans hBridge14
  have hInt17 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25784332991269963649850970991267505453511489 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 6256403145115462223175162920807688006250000) * (6256403145115462223175162920807688006250000 : Int) = (25801118059931288915026595991267505453511489 : Int) * 6256403145115462223175162920807688006250000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082P01U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (25801118059931288915026595991267505453511489) (6256403145115462223175162920807688006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082P01LogArgument = N3.frac (25801118059931288915026595991267505453511489) (6256403145115462223175162920807688006250000) := rfl
  have hInt23 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25801118059931288915026595991267505453511489 : Int) * 6256403145115462223175162920807688006250000 = (25801118059931288915026595991267505453511489 : Int) * 6256403145115462223175162920807688006250000 := rfl
  have hBridge26 : ((q11EdgeS000G029082P01U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082P01AtanArgument_exact : q11EdgeS000G029082P01U / q11EdgeS000G029082Y = q11EdgeS000G029082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G029082P01U = N3.frac (5077827585815607785567) (2501280301188865602500) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5077827585815607785567 : Int) * 1000512120475546241 * (129557202275000000000 : Int) = (5077827585815607785567 : Int) * 2501280301188865602500 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082P01U / q11EdgeS000G029082Y) = N3.frac (5077827585815607785567) (129557202275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082P01AtanArgument = N3.frac (5077827585815607785567) (129557202275000000000) := rfl
  have hInt10 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077827585815607785567 : Int) * 129557202275000000000 = (5077827585815607785567 : Int) * 129557202275000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082P01U / q11EdgeS000G029082Y) = q11EdgeS000G029082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082P01LogK : Int := 2
def q11EdgeS000G029082P01LogDown : Rat := ((283395953099 : Rat) / 274877906944)
def q11EdgeS000G029082P01LogUp : Rat := ((1133583812397 : Rat) / 1099511627776)
def q11EdgeS000G029082P01LogY : Rat := ((8518046155 : Rat) / 558273860043)
theorem q11EdgeS000G029082P01LogK_exact : logRed q11EdgeS000G029082P01LogArgument = q11EdgeS000G029082P01LogK := by
  have hBridge1 : q11EdgeS000G029082P01LogArgument = N3.frac (25801118059931288915026595991267505453511489) (6256403145115462223175162920807688006250000) := rfl
  have hInt2 : (6256403145115462223175162920807688006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1477210034683621678142879230331458091109409 : Int) * 25801118059931288915026595991267505453511489 + (-6091946062322351723404505580306628391521078 : Int) * 6256403145115462223175162920807688006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082P01LogArgument.num = (25801118059931288915026595991267505453511489 : Int) ∧ q11EdgeS000G029082P01LogArgument.den = (6256403145115462223175162920807688006250000 : Nat) := N3.canonical hInt2 (1477210034683621678142879230331458091109409) (-6091946062322351723404505580306628391521078) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25801118059931288915026595991267505453511489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25801118059931288915026595991267505453511489 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25801118059931288915026595991267505453511489 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6256403145115462223175162920807688006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6256403145115462223175162920807688006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6256403145115462223175162920807688006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25801118059931288915026595991267505453511489 : Int) * 1 * (25025612580461848892700651683230752025000000 : Int) = (25801118059931288915026595991267505453511489 : Int) * 6256403145115462223175162920807688006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082P01LogArgument / pow2z (2 : Int)) = N3.frac (25801118059931288915026595991267505453511489) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25801118059931288915026595991267505453511489 : Int) * 3 ≤ (4 : Int) * 25025612580461848892700651683230752025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22699096142053528825722818759120491739465533 rfl
  have hBridge42 : (q11EdgeS000G029082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt45 : (2 : Int) * 25025612580461848892700651683230752025000000 ≤ (25801118059931288915026595991267505453511489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27352129018870168959678484607341012310534467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G029082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G029082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25801118059931288915026595991267505453511489 : Int) - (Nat.log2 6256403145115462223175162920807688006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G029082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G029082P01LogDown_exact : rdn (q11EdgeS000G029082P01LogArgument / pow2z q11EdgeS000G029082P01LogK) = q11EdgeS000G029082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G029082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P01LogArgument = N3.frac (25801118059931288915026595991267505453511489) (6256403145115462223175162920807688006250000) := rfl
  have hInt10 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25801118059931288915026595991267505453511489 : Int) * 1 * (25025612580461848892700651683230752025000000 : Int) = (25801118059931288915026595991267505453511489 : Int) * 6256403145115462223175162920807688006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P01LogArgument / pow2z q11EdgeS000G029082P01LogK) = N3.frac (25801118059931288915026595991267505453511489) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25025612580461848892700651683230752025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133583812396 : Int) * 25025612580461848892700651683230752025000000 ≤ (25801118059931288915026595991267505453511489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10560627456161633220460779959777263607518464 rfl
  have hInt18 : (25801118059931288915026595991267505453511489 : Int) * 1099511627776 < ((1133583812396 : Int)+1) * 25025612580461848892700651683230752025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14464985124300215672239871723453488417481535 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082P01LogArgument / pow2z q11EdgeS000G029082P01LogK)) = N3.frac (1133583812396) 1099511627776 := root129_rdn_cert (1133583812396 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P01LogDown = N3.frac (283395953099) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133583812396 : Int) * 274877906944 = (283395953099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082P01LogArgument / pow2z q11EdgeS000G029082P01LogK)) = q11EdgeS000G029082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P01LogUp_exact : rup (q11EdgeS000G029082P01LogArgument / pow2z q11EdgeS000G029082P01LogK) = q11EdgeS000G029082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G029082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P01LogArgument = N3.frac (25801118059931288915026595991267505453511489) (6256403145115462223175162920807688006250000) := rfl
  have hInt10 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25801118059931288915026595991267505453511489 : Int) * 1 * (25025612580461848892700651683230752025000000 : Int) = (25801118059931288915026595991267505453511489 : Int) * 6256403145115462223175162920807688006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P01LogArgument / pow2z q11EdgeS000G029082P01LogK) = N3.frac (25801118059931288915026595991267505453511489) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25025612580461848892700651683230752025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133583812397 : Int)-1) * 25025612580461848892700651683230752025000000 < (25801118059931288915026595991267505453511489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10560627456161633220460779959777263607518463 rfl
  have hInt18 : (25801118059931288915026595991267505453511489 : Int) * 1099511627776 ≤ (1133583812397 : Int) * 25025612580461848892700651683230752025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14464985124300215672239871723453488417481536 rfl
  have hBridge19 : (rup (q11EdgeS000G029082P01LogArgument / pow2z q11EdgeS000G029082P01LogK)) = N3.frac (1133583812397) 1099511627776 := root129_rup_cert (1133583812397 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P01LogUp = N3.frac (1133583812397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133583812397 : Int) * 1099511627776 = (1133583812397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082P01LogArgument / pow2z q11EdgeS000G029082P01LogK)) = q11EdgeS000G029082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P01LogY_exact : logCoordinate q11EdgeS000G029082P01LogDown = q11EdgeS000G029082P01LogY := by
  have hBridge1 : q11EdgeS000G029082P01LogDown = N3.frac (283395953099) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((283395953099 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (8518046155 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082P01LogDown - (1 : Rat)) = N3.frac (8518046155) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((283395953099 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (558273860043 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082P01LogDown + (1 : Rat)) = N3.frac (558273860043) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8518046155 : Int) * 274877906944 * (558273860043 : Int) = (8518046155 : Int) * 274877906944 * (558273860043 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082P01LogDown - (1 : Rat)) / (q11EdgeS000G029082P01LogDown + (1 : Rat))) = N3.frac (8518046155) (558273860043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082P01LogDown = ((q11EdgeS000G029082P01LogDown - (1 : Rat)) / (q11EdgeS000G029082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082P01LogDown = N3.frac (8518046155) (558273860043) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt23 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8518046155 : Int) * 558273860043 = (8518046155 : Int) * 558273860043 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082P01LogDown = q11EdgeS000G029082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082P01LogH0 : Rat := ((75487685464587214998006623262777199110052682661149561995947465171376618621539336204734597707858056235362782237486237716 : Rat) / 75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391)
def q11EdgeS000G029082P01LogH1 : Rat := ((80739718637740523253922093536726379148312005072628576302642252907606478582718844726095260852133 : Rat) / 242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759)
def q11EdgeS000G029082P01LogH2 : Rat := ((777186871061997085950759137828497610936476765689553368575397835727741216 : Rat) / 3885288166794256820700775381540416640954250841262148425453256381892857955)
def q11EdgeS000G029082P01LogH3 : Rat := ((356237183685136464254972320071313581512607093037 : Rat) / 2493208760298606528593894516985733644359821802559)
def q11EdgeS000G029082P01LogH4 : Rat := ((127000731291596706079132 : Rat) / 1142788910293474223860113)
def q11EdgeS000G029082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P01LogP1 : Rat := ((72557110298710284025 : Rat) / 311669702807311151961849)
def q11EdgeS000G029082P01LogP2 : Rat := ((5264534254899209961494169282296170200625 : Rat) / 97138003647997656958203682479963648481551498801)
def q11EdgeS000G029082P01LogP3 : Rat := ((381979392604060538629512960320216893521589598548434982515625 : Rat) / 30274972728266936265200847128886363436007149412432325393142257521243049)
def q11EdgeS000G029082P01LogP4 : Rat := ((27715320921007179804456728970695912991774807090171848806123021190238252750390625 : Rat) / 9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601)
def q11EdgeS000G029082P01LogP5 : Rat := ((2010943597029670640019824642620483607153655844950118867474053464968812649845057157582671023447265625 : Rat) / 2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249)
def q11EdgeS000G029082P01LogP6 : Rat := ((145908256374167018918676882007850467965303372619913778442541688264309130843068709541243091325954674984413899453369140625 : Rat) / 916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401)
theorem q11EdgeS000G029082P01LogH6_exact : hsum (q11EdgeS000G029082P01LogY ^ 2) 6 0 = q11EdgeS000G029082P01LogH6 := by
  have hBridge1 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt2 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge6 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge8 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082P01LogH5_exact : hsum (q11EdgeS000G029082P01LogY ^ 2) 5 1 = q11EdgeS000G029082P01LogH5 := by
  have hBridge1 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt2 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge6 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge8 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72557110298710284025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 311669702807311151961849 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH6)) = q11EdgeS000G029082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 5 0 q11EdgeS000G029082P01LogH6 q11EdgeS000G029082P01LogH5 q11EdgeS000G029082P01LogH6_exact hBridge32
theorem q11EdgeS000G029082P01LogH4_exact : hsum (q11EdgeS000G029082P01LogY ^ 2) 4 2 = q11EdgeS000G029082P01LogH4 := by
  have hBridge1 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt2 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge6 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge8 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P01LogH4 = N3.frac (127000731291596706079132) (1142788910293474223860113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3428366730880422671580339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72557110298710284025 : Int) * (1 : Int) * (3428366730880422671580339 : Int) = (72557110298710284025 : Int) * 311669702807311151961849 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH5) = N3.frac (72557110298710284025) (3428366730880422671580339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3428366730880422671580339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1142788910293474223860113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3428366730880422671580339 + (72557110298710284025 : Int) * 9) * (1142788910293474223860113 : Int) = (127000731291596706079132 : Int) * 9 * 3428366730880422671580339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH5)) = N3.frac (127000731291596706079132) (1142788910293474223860113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1142788910293474223860113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1142788910293474223860113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127000731291596706079132 : Int) * 1142788910293474223860113 = (127000731291596706079132 : Int) * 1142788910293474223860113 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH5)) = q11EdgeS000G029082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 4 1 q11EdgeS000G029082P01LogH5 q11EdgeS000G029082P01LogH4 q11EdgeS000G029082P01LogH5_exact hBridge32
theorem q11EdgeS000G029082P01LogH3_exact : hsum (q11EdgeS000G029082P01LogY ^ 2) 3 3 = q11EdgeS000G029082P01LogH3 := by
  have hBridge1 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt2 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge6 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge8 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P01LogH3 = N3.frac (356237183685136464254972320071313581512607093037) (2493208760298606528593894516985733644359821802559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P01LogH4 = N3.frac (127000731291596706079132) (1142788910293474223860113) := rfl
  have hInt19 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1142788910293474223860113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (356172680042658075513413502426533377765688828937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72557110298710284025 : Int) * (127000731291596706079132 : Int) * (356172680042658075513413502426533377765688828937 : Int) = (9214806068341248794116806397171963845466300 : Int) * 311669702807311151961849 * 1142788910293474223860113 := rfl
  have hBridge23 : ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH4) = N3.frac (9214806068341248794116806397171963845466300) (356172680042658075513413502426533377765688828937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356172680042658075513413502426533377765688828937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2493208760298606528593894516985733644359821802559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 356172680042658075513413502426533377765688828937 + (9214806068341248794116806397171963845466300 : Int) * 7) * (2493208760298606528593894516985733644359821802559 : Int) = (356237183685136464254972320071313581512607093037 : Int) * 7 * 356172680042658075513413502426533377765688828937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH4)) = N3.frac (356237183685136464254972320071313581512607093037) (2493208760298606528593894516985733644359821802559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2493208760298606528593894516985733644359821802559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2493208760298606528593894516985733644359821802559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (356237183685136464254972320071313581512607093037 : Int) * 2493208760298606528593894516985733644359821802559 = (356237183685136464254972320071313581512607093037 : Int) * 2493208760298606528593894516985733644359821802559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH4)) = q11EdgeS000G029082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 3 2 q11EdgeS000G029082P01LogH4 q11EdgeS000G029082P01LogH3 q11EdgeS000G029082P01LogH4_exact hBridge32
theorem q11EdgeS000G029082P01LogH2_exact : hsum (q11EdgeS000G029082P01LogY ^ 2) 2 4 = q11EdgeS000G029082P01LogH2 := by
  have hBridge1 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt2 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge6 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge8 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P01LogH2 = N3.frac (777186871061997085950759137828497610936476765689553368575397835727741216) (3885288166794256820700775381540416640954250841262148425453256381892857955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P01LogH3 = N3.frac (356237183685136464254972320071313581512607093037) (2493208760298606528593894516985733644359821802559) := rfl
  have hInt19 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2493208760298606528593894516985733644359821802559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (777057633358851364140155076308083328190850168252429685090651276378571591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72557110298710284025 : Int) * (356237183685136464254972320071313581512607093037 : Int) * (777057633358851364140155076308083328190850168252429685090651276378571591 : Int) = (25847540629144362120812304082856549125319487424736696949311869833925 : Int) * 311669702807311151961849 * 2493208760298606528593894516985733644359821802559 := rfl
  have hBridge23 : ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH3) = N3.frac (25847540629144362120812304082856549125319487424736696949311869833925) (777057633358851364140155076308083328190850168252429685090651276378571591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (777057633358851364140155076308083328190850168252429685090651276378571591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3885288166794256820700775381540416640954250841262148425453256381892857955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 777057633358851364140155076308083328190850168252429685090651276378571591 + (25847540629144362120812304082856549125319487424736696949311869833925 : Int) * 5) * (3885288166794256820700775381540416640954250841262148425453256381892857955 : Int) = (777186871061997085950759137828497610936476765689553368575397835727741216 : Int) * 5 * 777057633358851364140155076308083328190850168252429685090651276378571591 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH3)) = N3.frac (777186871061997085950759137828497610936476765689553368575397835727741216) (3885288166794256820700775381540416640954250841262148425453256381892857955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3885288166794256820700775381540416640954250841262148425453256381892857955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3885288166794256820700775381540416640954250841262148425453256381892857955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (777186871061997085950759137828497610936476765689553368575397835727741216 : Int) * 3885288166794256820700775381540416640954250841262148425453256381892857955 = (777186871061997085950759137828497610936476765689553368575397835727741216 : Int) * 3885288166794256820700775381540416640954250841262148425453256381892857955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH3)) = q11EdgeS000G029082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 2 3 q11EdgeS000G029082P01LogH3 q11EdgeS000G029082P01LogH2 q11EdgeS000G029082P01LogH3_exact hBridge32
theorem q11EdgeS000G029082P01LogH1_exact : hsum (q11EdgeS000G029082P01LogY ^ 2) 1 5 = q11EdgeS000G029082P01LogH1 := by
  have hBridge1 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt2 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge6 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge8 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P01LogH1 = N3.frac (80739718637740523253922093536726379148312005072628576302642252907606478582718844726095260852133) (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P01LogH2 = N3.frac (777186871061997085950759137828497610936476765689553368575397835727741216) (3885288166794256820700775381540416640954250841262148425453256381892857955) := rfl
  have hInt19 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3885288166794256820700775381540416640954250841262148425453256381892857955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72557110298710284025 : Int) * (777186871061997085950759137828497610936476765689553368575397835727741216 : Int) * (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 : Int) = (11278086705270970076087777655000212303313958160490014105307109152642449319689926240611774880 : Int) * 311669702807311151961849 * 3885288166794256820700775381540416640954250841262148425453256381892857955 := rfl
  have hBridge23 : ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH2) = N3.frac (11278086705270970076087777655000212303313958160490014105307109152642449319689926240611774880) (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 + (11278086705270970076087777655000212303313958160490014105307109152642449319689926240611774880 : Int) * 3) * (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 : Int) = (80739718637740523253922093536726379148312005072628576302642252907606478582718844726095260852133 : Int) * 3 * 242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH2)) = N3.frac (80739718637740523253922093536726379148312005072628576302642252907606478582718844726095260852133) (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80739718637740523253922093536726379148312005072628576302642252907606478582718844726095260852133 : Int) * 242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 = (80739718637740523253922093536726379148312005072628576302642252907606478582718844726095260852133 : Int) * 242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH2)) = q11EdgeS000G029082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 1 4 q11EdgeS000G029082P01LogH2 q11EdgeS000G029082P01LogH1 q11EdgeS000G029082P01LogH2_exact hBridge32
theorem q11EdgeS000G029082P01LogH0_exact : hsum (q11EdgeS000G029082P01LogY ^ 2) 0 6 = q11EdgeS000G029082P01LogH0 := by
  have hBridge1 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt2 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge6 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge8 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P01LogH0 = N3.frac (75487685464587214998006623262777199110052682661149561995947465171376618621539336204734597707858056235362782237486237716) (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P01LogH1 = N3.frac (80739718637740523253922093536726379148312005072628576302642252907606478582718844726095260852133) (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759) := rfl
  have hInt19 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72557110298710284025 : Int) * (80739718637740523253922093536726379148312005072628576302642252907606478582718844726095260852133 : Int) * (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 : Int) = (5858240670685373583570441057605730687343933950477386234496330015558674827235988616238239276978696513977111957075325 : Int) * 311669702807311151961849 * 242185321653105756851538017277214136808026073343404258865610837395361508400197464399563947231759 := rfl
  have hBridge23 : ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH1) = N3.frac (5858240670685373583570441057605730687343933950477386234496330015558674827235988616238239276978696513977111957075325) (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 + (5858240670685373583570441057605730687343933950477386234496330015558674827235988616238239276978696513977111957075325 : Int) * 1) * (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 : Int) = (75487685464587214998006623262777199110052682661149561995947465171376618621539336204734597707858056235362782237486237716 : Int) * 1 * 75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH1)) = N3.frac (75487685464587214998006623262777199110052682661149561995947465171376618621539336204734597707858056235362782237486237716) (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75487685464587214998006623262777199110052682661149561995947465171376618621539336204734597707858056235362782237486237716 : Int) * 75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 = (75487685464587214998006623262777199110052682661149561995947465171376618621539336204734597707858056235362782237486237716 : Int) * 75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P01LogY ^ 2) * q11EdgeS000G029082P01LogH1)) = q11EdgeS000G029082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 0 5 q11EdgeS000G029082P01LogH1 q11EdgeS000G029082P01LogH0 q11EdgeS000G029082P01LogH1_exact hBridge32
theorem q11EdgeS000G029082P01LogP0_exact : (q11EdgeS000G029082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P01LogP0 := by
  have hBridge1 : q11EdgeS000G029082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082P01LogP1_exact : (q11EdgeS000G029082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P01LogP1 := by
  have hBridge1 : q11EdgeS000G029082P01LogP1 = N3.frac (72557110298710284025) (311669702807311151961849) := rfl
  have hBridge2 : q11EdgeS000G029082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt4 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge8 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge10 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (72557110298710284025 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 1 * 311669702807311151961849 := rfl
  have hBridge15 : (q11EdgeS000G029082P01LogP0 * (q11EdgeS000G029082P01LogY ^ 2)) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72557110298710284025 : Int) * 311669702807311151961849 = (72557110298710284025 : Int) * 311669702807311151961849 := rfl
  have hBridge19 : (q11EdgeS000G029082P01LogP0 * (q11EdgeS000G029082P01LogY ^ 2)) = q11EdgeS000G029082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 0 q11EdgeS000G029082P01LogP0 q11EdgeS000G029082P01LogP1 q11EdgeS000G029082P01LogP0_exact hBridge19
theorem q11EdgeS000G029082P01LogP2_exact : (q11EdgeS000G029082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P01LogP2 := by
  have hBridge1 : q11EdgeS000G029082P01LogP2 = N3.frac (5264534254899209961494169282296170200625) (97138003647997656958203682479963648481551498801) := rfl
  have hBridge2 : q11EdgeS000G029082P01LogP1 = N3.frac (72557110298710284025) (311669702807311151961849) := rfl
  have hBridge3 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt4 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge8 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge10 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge9.trans hBridge8
  have hInt11 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97138003647997656958203682479963648481551498801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72557110298710284025 : Int) * (72557110298710284025 : Int) * (97138003647997656958203682479963648481551498801 : Int) = (5264534254899209961494169282296170200625 : Int) * 311669702807311151961849 * 311669702807311151961849 := rfl
  have hBridge15 : (q11EdgeS000G029082P01LogP1 * (q11EdgeS000G029082P01LogY ^ 2)) = N3.frac (5264534254899209961494169282296170200625) (97138003647997656958203682479963648481551498801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97138003647997656958203682479963648481551498801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97138003647997656958203682479963648481551498801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5264534254899209961494169282296170200625 : Int) * 97138003647997656958203682479963648481551498801 = (5264534254899209961494169282296170200625 : Int) * 97138003647997656958203682479963648481551498801 := rfl
  have hBridge19 : (q11EdgeS000G029082P01LogP1 * (q11EdgeS000G029082P01LogY ^ 2)) = q11EdgeS000G029082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 1 q11EdgeS000G029082P01LogP1 q11EdgeS000G029082P01LogP2 q11EdgeS000G029082P01LogP1_exact hBridge19
theorem q11EdgeS000G029082P01LogP3_exact : (q11EdgeS000G029082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P01LogP3 := by
  have hBridge1 : q11EdgeS000G029082P01LogP3 = N3.frac (381979392604060538629512960320216893521589598548434982515625) (30274972728266936265200847128886363436007149412432325393142257521243049) := rfl
  have hBridge2 : q11EdgeS000G029082P01LogP2 = N3.frac (5264534254899209961494169282296170200625) (97138003647997656958203682479963648481551498801) := rfl
  have hBridge3 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt4 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge8 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge10 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge9.trans hBridge8
  have hInt11 : (97138003647997656958203682479963648481551498801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30274972728266936265200847128886363436007149412432325393142257521243049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5264534254899209961494169282296170200625 : Int) * (72557110298710284025 : Int) * (30274972728266936265200847128886363436007149412432325393142257521243049 : Int) = (381979392604060538629512960320216893521589598548434982515625 : Int) * 97138003647997656958203682479963648481551498801 * 311669702807311151961849 := rfl
  have hBridge15 : (q11EdgeS000G029082P01LogP2 * (q11EdgeS000G029082P01LogY ^ 2)) = N3.frac (381979392604060538629512960320216893521589598548434982515625) (30274972728266936265200847128886363436007149412432325393142257521243049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30274972728266936265200847128886363436007149412432325393142257521243049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30274972728266936265200847128886363436007149412432325393142257521243049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (381979392604060538629512960320216893521589598548434982515625 : Int) * 30274972728266936265200847128886363436007149412432325393142257521243049 = (381979392604060538629512960320216893521589598548434982515625 : Int) * 30274972728266936265200847128886363436007149412432325393142257521243049 := rfl
  have hBridge19 : (q11EdgeS000G029082P01LogP2 * (q11EdgeS000G029082P01LogY ^ 2)) = q11EdgeS000G029082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 2 q11EdgeS000G029082P01LogP2 q11EdgeS000G029082P01LogP3 q11EdgeS000G029082P01LogP2_exact hBridge19
theorem q11EdgeS000G029082P01LogP4_exact : (q11EdgeS000G029082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P01LogP4 := by
  have hBridge1 : q11EdgeS000G029082P01LogP4 = N3.frac (27715320921007179804456728970695912991774807090171848806123021190238252750390625) (9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601) := rfl
  have hBridge2 : q11EdgeS000G029082P01LogP3 = N3.frac (381979392604060538629512960320216893521589598548434982515625) (30274972728266936265200847128886363436007149412432325393142257521243049) := rfl
  have hBridge3 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt4 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge8 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge10 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge9.trans hBridge8
  have hInt11 : (30274972728266936265200847128886363436007149412432325393142257521243049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381979392604060538629512960320216893521589598548434982515625 : Int) * (72557110298710284025 : Int) * (9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601 : Int) = (27715320921007179804456728970695912991774807090171848806123021190238252750390625 : Int) * 30274972728266936265200847128886363436007149412432325393142257521243049 * 311669702807311151961849 := rfl
  have hBridge15 : (q11EdgeS000G029082P01LogP3 * (q11EdgeS000G029082P01LogY ^ 2)) = N3.frac (27715320921007179804456728970695912991774807090171848806123021190238252750390625) (9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27715320921007179804456728970695912991774807090171848806123021190238252750390625 : Int) * 9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601 = (27715320921007179804456728970695912991774807090171848806123021190238252750390625 : Int) * 9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601 := rfl
  have hBridge19 : (q11EdgeS000G029082P01LogP3 * (q11EdgeS000G029082P01LogY ^ 2)) = q11EdgeS000G029082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 3 q11EdgeS000G029082P01LogP3 q11EdgeS000G029082P01LogP4 q11EdgeS000G029082P01LogP3_exact hBridge19
theorem q11EdgeS000G029082P01LogP5_exact : (q11EdgeS000G029082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P01LogP5 := by
  have hBridge1 : q11EdgeS000G029082P01LogP5 = N3.frac (2010943597029670640019824642620483607153655844950118867474053464968812649845057157582671023447265625) (2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249) := rfl
  have hBridge2 : q11EdgeS000G029082P01LogP4 = N3.frac (27715320921007179804456728970695912991774807090171848806123021190238252750390625) (9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601) := rfl
  have hBridge3 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt4 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge8 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge10 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge9.trans hBridge8
  have hInt11 : (9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27715320921007179804456728970695912991774807090171848806123021190238252750390625 : Int) * (72557110298710284025 : Int) * (2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249 : Int) = (2010943597029670640019824642620483607153655844950118867474053464968812649845057157582671023447265625 : Int) * 9435791752718406111098883790021330005507509351041724371387435223195902924683018093489504437601 * 311669702807311151961849 := rfl
  have hBridge15 : (q11EdgeS000G029082P01LogP4 * (q11EdgeS000G029082P01LogY ^ 2)) = N3.frac (2010943597029670640019824642620483607153655844950118867474053464968812649845057157582671023447265625) (2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2010943597029670640019824642620483607153655844950118867474053464968812649845057157582671023447265625 : Int) * 2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249 = (2010943597029670640019824642620483607153655844950118867474053464968812649845057157582671023447265625 : Int) * 2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249 := rfl
  have hBridge19 : (q11EdgeS000G029082P01LogP4 * (q11EdgeS000G029082P01LogY ^ 2)) = q11EdgeS000G029082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 4 q11EdgeS000G029082P01LogP4 q11EdgeS000G029082P01LogP5 q11EdgeS000G029082P01LogP4_exact hBridge19
theorem q11EdgeS000G029082P01LogP6_exact : (q11EdgeS000G029082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P01LogP6 := by
  have hBridge1 : q11EdgeS000G029082P01LogP6 = N3.frac (145908256374167018918676882007850467965303372619913778442541688264309130843068709541243091325954674984413899453369140625) (916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401) := rfl
  have hBridge2 : q11EdgeS000G029082P01LogP5 = N3.frac (2010943597029670640019824642620483607153655844950118867474053464968812649845057157582671023447265625) (2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249) := rfl
  have hBridge3 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hInt4 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge8 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge10 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge9.trans hBridge8
  have hInt11 : (2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2010943597029670640019824642620483607153655844950118867474053464968812649845057157582671023447265625 : Int) * (72557110298710284025 : Int) * (916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401 : Int) = (145908256374167018918676882007850467965303372619913778442541688264309130843068709541243091325954674984413899453369140625 : Int) * 2940850411321423232120378681365698443351896314046717582196609175637443894027744164264351667607054969046057342553084249 * 311669702807311151961849 := rfl
  have hBridge15 : (q11EdgeS000G029082P01LogP5 * (q11EdgeS000G029082P01LogY ^ 2)) = N3.frac (145908256374167018918676882007850467965303372619913778442541688264309130843068709541243091325954674984413899453369140625) (916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145908256374167018918676882007850467965303372619913778442541688264309130843068709541243091325954674984413899453369140625 : Int) * 916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401 = (145908256374167018918676882007850467965303372619913778442541688264309130843068709541243091325954674984413899453369140625 : Int) * 916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401 := rfl
  have hBridge19 : (q11EdgeS000G029082P01LogP5 * (q11EdgeS000G029082P01LogY ^ 2)) = q11EdgeS000G029082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01LogY ^ 2) 5 q11EdgeS000G029082P01LogP5 q11EdgeS000G029082P01LogP6 q11EdgeS000G029082P01LogP5_exact hBridge19
def q11EdgeS000G029082P01LogPositive : QI := ⟨((48681302835 : Rat) / 34359738368), ((778900845361 : Rat) / 549755813888)⟩
theorem q11EdgeS000G029082P01LogPositive_exact : logPos q11EdgeS000G029082P01LogArgument q11EdgeS000G029082P01LogK = q11EdgeS000G029082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082P01LogArgument q11EdgeS000G029082P01LogK q11EdgeS000G029082P01LogDown q11EdgeS000G029082P01LogUp q11EdgeS000G029082P01LogY q11EdgeS000G029082P01LogH0 q11EdgeS000G029082P01LogP6 q11EdgeS000G029082P01LogPositive
    q11EdgeS000G029082P01LogDown_exact q11EdgeS000G029082P01LogUp_exact q11EdgeS000G029082P01LogY_exact q11EdgeS000G029082P01LogH0_exact q11EdgeS000G029082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P01LogDown = N3.frac (283395953099) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G029082P01LogUp = N3.frac (1133583812397) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082P01LogY = N3.frac (8518046155) (558273860043) := rfl
  have hBridge7 : q11EdgeS000G029082P01LogH0 = N3.frac (75487685464587214998006623262777199110052682661149561995947465171376618621539336204734597707858056235362782237486237716) (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391) := rfl
  have hBridge8 : q11EdgeS000G029082P01LogP6 = N3.frac (145908256374167018918676882007850467965303372619913778442541688264309130843068709541243091325954674984413899453369140625) (916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (283395953099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283395953098 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (558273860043 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558273860042 rfl
  have hInt15 : (0 : Int) * 558273860043 ≤ (8518046155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8518046155 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G029082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8518046155 : Int) * (75487685464587214998006623262777199110052682661149561995947465171376618621539336204734597707858056235362782237486237716 : Int) * (42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813 : Int) = (643007588921476515375928649948032875501053675389240194439514431285041022306104542939991832800892129201405722268121944042189781980 : Int) * 558273860043 * 75481827223916529624423052821719593379365338727199084609712968841361059946712100216118359468581077538848805125529162391 := rfl
  have hBridge21 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogH0) = N3.frac (643007588921476515375928649948032875501053675389240194439514431285041022306104542939991832800892129201405722268121944042189781980) (42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (643007588921476515375928649948032875501053675389240194439514431285041022306104542939991832800892129201405722268121944042189781980 : Int) * (42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813 : Int) = (1286015177842953030751857299896065751002107350778480388879028862570082044612209085879983665601784258402811444536243888084379563960 : Int) * 1 * 42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogH0)) = N3.frac (1286015177842953030751857299896065751002107350778480388879028862570082044612209085879983665601784258402811444536243888084379563960) (42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (511699290310946585253803837948953062870146849938046060599612619965289062722532363701063993196924586759609468969196785468874236661292368742209729202965243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8518046155 : Int) * (145908256374167018918676882007850467965303372619913778442541688264309130843068709541243091325954674984413899453369140625 : Int) * (511699290310946585253803837948953062870146849938046060599612619965289062722532363701063993196924586759609468969196785468874236661292368742209729202965243 : Int) = (1242853262190727616828047872474359358466803066553588836894014116147007015709193329708597527989362070955261501167327610096435546875 : Int) * 558273860043 * 916573973697306738282210899508742885062307781848082276286668844005990720092598931171669472678772384998327266145451827217236730537502130816401 := rfl
  have hBridge31 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) = N3.frac (1242853262190727616828047872474359358466803066553588836894014116147007015709193329708597527989362070955261501167327610096435546875) (511699290310946585253803837948953062870146849938046060599612619965289062722532363701063993196924586759609468969196785468874236661292368742209729202965243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (558273860043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (8518046155 : Int) * (8518046155 : Int) * (311669702807311151961849 : Int) = (72557110298710284025 : Int) * 558273860043 * 558273860043 := rfl
  have hBridge36 : (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) = N3.frac (72557110298710284025) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G029082P01LogY ^ 2) = (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogY) := pow_two q11EdgeS000G029082P01LogY
  have hBridge38 : (q11EdgeS000G029082P01LogY ^ 2) = N3.frac (72557110298710284025) (311669702807311151961849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 311669702807311151961849 - (72557110298710284025 : Int) * 1) * (311669702807311151961849 : Int) = (311597145697012441677824 : Int) * 1 * 311669702807311151961849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2)) = N3.frac (311597145697012441677824) (311669702807311151961849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (511699290310946585253803837948953062870146849938046060599612619965289062722532363701063993196924586759609468969196785468874236661292368742209729202965243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (311669702807311151961849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (511580166053720283594855310444702919975783795937467463073440588687711643036224541996633763526932521179087885461750343824217768721160911057696707280109568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311597145697012441677824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1242853262190727616828047872474359358466803066553588836894014116147007015709193329708597527989362070955261501167327610096435546875 : Int) * 311669702807311151961849 * (511580166053720283594855310444702919975783795937467463073440588687711643036224541996633763526932521179087885461750343824217768721160911057696707280109568 : Int) = (1242853262190727616828047872474359358466803066553588836894014116147007015709193329708597527989362070955261501167327610096435546875 : Int) * 511699290310946585253803837948953062870146849938046060599612619965289062722532363701063993196924586759609468969196785468874236661292368742209729202965243 * (311597145697012441677824 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) / ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2))) = N3.frac (1242853262190727616828047872474359358466803066553588836894014116147007015709193329708597527989362070955261501167327610096435546875) (511580166053720283594855310444702919975783795937467463073440588687711643036224541996633763526932521179087885461750343824217768721160911057696707280109568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (511580166053720283594855310444702919975783795937467463073440588687711643036224541996633763526932521179087885461750343824217768721160911057696707280109568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (255790083026860141797427655222351459987891897968733731536720294343855821518112270998316881763466260589543942730875171912108884360580455528848353640054784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1242853262190727616828047872474359358466803066553588836894014116147007015709193329708597527989362070955261501167327610096435546875 : Int) * (255790083026860141797427655222351459987891897968733731536720294343855821518112270998316881763466260589543942730875171912108884360580455528848353640054784 : Int) = (1242853262190727616828047872474359358466803066553588836894014116147007015709193329708597527989362070955261501167327610096435546875 : Int) * 1 * 511580166053720283594855310444702919975783795937467463073440588687711643036224541996633763526932521179087885461750343824217768721160911057696707280109568 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) / ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2)))) = N3.frac (1242853262190727616828047872474359358466803066553588836894014116147007015709193329708597527989362070955261501167327610096435546875) (255790083026860141797427655222351459987891897968733731536720294343855821518112270998316881763466260589543942730875171912108884360580455528848353640054784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G029082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G029082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G029082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G029082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133583812397 : Int) * 274877906944 - (283395953099 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G029082P01LogUp - q11EdgeS000G029082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133583812396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (283395953099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1133583812396 : Int) = (1 : Int) * 1099511627776 * (283395953099 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G029082P01LogUp - q11EdgeS000G029082P01LogDown) / q11EdgeS000G029082P01LogDown) = N3.frac (1) (1133583812396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (255790083026860141797427655222351459987891897968733731536720294343855821518112270998316881763466260589543942730875171912108884360580455528848353640054784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1286015177842953030751857299896065751002107350778480388879028862570082044612209085879983665601784258402811444536243888084379563960 : Int) * 255790083026860141797427655222351459987891897968733731536720294343855821518112270998316881763466260589543942730875171912108884360580455528848353640054784 - (1242853262190727616828047872474359358466803066553588836894014116147007015709193329708597527989362070955261501167327610096435546875 : Int) * 42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813) * (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 : Int) = (85868284015478571834507835031389788084452812330541909675042455810562649059485364958592261781462071956158862744706750718082975240481463376970736335046455 : Int) * 42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813 * 255790083026860141797427655222351459987891897968733731536720294343855821518112270998316881763466260589543942730875171912108884360580455528848353640054784 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) / ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2))))) = N3.frac (85868284015478571834507835031389788084452812330541909675042455810562649059485364958592261781462071956158862744706750718082975240481463376970736335046455) (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G029082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((85868284015478571834507835031389788084452812330541909675042455810562649059485364958592261781462071956158862744706750718082975240481463376970736335046455 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624) * (1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000 : Int) = (1900898042226434709473076510361793812195104377532540963722966561486991391097568712620471668655147435528362355687132585002716127580037385307185470514582461415640809048483 : Int) * 2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) / ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2))))) + ((q11EdgeS000G029082P01LogK : Rat) * L2.lo)) = N3.frac (1900898042226434709473076510361793812195104377532540963722966561486991391097568712620471668655147435528362355687132585002716127580037385307185470514582461415640809048483) (1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (255790083026860141797427655222351459987891897968733731536720294343855821518112270998316881763466260589543942730875171912108884360580455528848353640054784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1286015177842953030751857299896065751002107350778480388879028862570082044612209085879983665601784258402811444536243888084379563960 : Int) * 255790083026860141797427655222351459987891897968733731536720294343855821518112270998316881763466260589543942730875171912108884360580455528848353640054784 + (1242853262190727616828047872474359358466803066553588836894014116147007015709193329708597527989362070955261501167327610096435546875 : Int) * 42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813) * (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 : Int) = (85868284015478571834535177803157984092023029383736345580928725478026828013897033269147495935807674209412451890322516683643990993507144584392857917077705 : Int) * 42139531047394683881859418745615480504862674516753629518800613245344024250320884074067851066685396337721408727987448650988153242813 * 255790083026860141797427655222351459987891897968733731536720294343855821518112270998316881763466260589543942730875171912108884360580455528848353640054784 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) / ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2))))) = N3.frac (85868284015478571834535177803157984092023029383736345580928725478026828013897033269147495935807674209412451890322516683643990993507144584392857917077705) (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133583812396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((85868284015478571834535177803157984092023029383736345580928725478026828013897033269147495935807674209412451890322516683643990993507144584392857917077705 : Int) * 1133583812396 + (1 : Int) * 2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624) * (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 : Int) = (85868284017960691711801510968097566233947433939069521663496260694564640828070706527535963793232981574208966071689076066214345990368494567405221556533449 : Int) * 2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 * 1133583812396 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) / ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2))))) + ((q11EdgeS000G029082P01LogUp - q11EdgeS000G029082P01LogDown) / q11EdgeS000G029082P01LogDown)) = N3.frac (85868284017960691711801510968097566233947433939069521663496260694564640828070706527535963793232981574208966071689076066214345990368494567405221556533449) (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G029082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((85868284017960691711801510968097566233947433939069521663496260694564640828070706527535963793232981574208966071689076066214345990368494567405221556533449 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624) * (1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000 : Int) = (1900898042227618276464368060885217341471493513858100267058245752808991004793854526926973309969257895609469054069404629700049147547100471326940300244339657852348622206557 : Int) * 2813690913295461559771704207445866059866810877656071046903923237782414036699234980981485699398128866484983370039626891033197727966385010817331890040602624 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) / ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2))))) + ((q11EdgeS000G029082P01LogUp - q11EdgeS000G029082P01LogDown) / q11EdgeS000G029082P01LogDown)) + ((q11EdgeS000G029082P01LogK : Rat) * L2.hi)) = N3.frac (1900898042227618276464368060885217341471493513858100267058245752808991004793854526926973309969257895609469054069404629700049147547100471326940300244339657852348622206557) (1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557801690720 : Int) * 1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000 ≤ (1900898042226434709473076510361793812195104377532540963722966561486991391097568712620471668655147435528362355687132585002716127580037385307185470514582461415640809048483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310297065134098769294795375794562944750477387801029427936521263309220477646005488658036442547465506483487133947199895425050605879884930534792559451939263031133033463808 rfl
  have hInt114 : (1900898042226434709473076510361793812195104377532540963722966561486991391097568712620471668655147435528362355687132585002716127580037385307185470514582461415640809048483 : Int) * 1099511627776 < ((1557801690720 : Int)+1) * 1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031375314023664501928131816629193683222512113034423151039119623847463461667518271651891354483044855419218711904520385714894294616781506050315191460060736968866966536191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) / ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2))))) + ((q11EdgeS000G029082P01LogK : Rat) * L2.lo))) = N3.frac (1557801690720) 1099511627776 := root129_rdn_cert (1557801690720 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557801690722 : Int)-1) * 1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000 < (1900898042227618276464368060885217341471493513858100267058245752808991004793854526926973309969257895609469054069404629700049147547100471326940300244339657852348622206557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269970355153251030676217674312217001695968970758946386833608990598936311811769949641392326762850066409783054519937644224549321045760222552738047914733866962347970527231 rfl
  have hInt118 : (1900898042227618276464368060885217341471493513858100267058245752808991004793854526926973309969257895609469054069404629700049147547100471326940300244339657852348622206557 : Int) * 1099511627776 ≤ (1557801690722 : Int) * 1341672379157763271222927192423756627972989500835452578975640887156683939313523760309927797030510361902705845851720281139944900496666436585107750912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1071702024004512240546709518111539626277020530076506192142031896557747627501753810668535470267660295492922791331782636915395579450906214032369702997266133037652029472768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) / ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2))))) + ((q11EdgeS000G029082P01LogUp - q11EdgeS000G029082P01LogDown) / q11EdgeS000G029082P01LogDown)) + ((q11EdgeS000G029082P01LogK : Rat) * L2.hi))) = N3.frac (1557801690722) 1099511627776 := root129_rup_cert (1557801690722 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G029082P01LogPositive.lo = N3.frac (48681302835) (34359738368) := rfl
  have hBridge121 : q11EdgeS000G029082P01LogPositive.hi = N3.frac (778900845361) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557801690720 : Int) * 34359738368 = (48681302835 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) / ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2))))) + ((q11EdgeS000G029082P01LogK : Rat) * L2.lo))) = q11EdgeS000G029082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557801690722 : Int) * 549755813888 = (778900845361 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P01LogY * q11EdgeS000G029082P01LogP6) / ((1 : Rat) - (q11EdgeS000G029082P01LogY ^ 2))))) + ((q11EdgeS000G029082P01LogUp - q11EdgeS000G029082P01LogDown) / q11EdgeS000G029082P01LogDown)) + ((q11EdgeS000G029082P01LogK : Rat) * L2.hi))) = q11EdgeS000G029082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G029082P01LogValue : QI := ⟨((48681302835 : Rat) / 34359738368), ((778900845361 : Rat) / 549755813888)⟩
theorem q11EdgeS000G029082P01LogValue_exact : logI q11EdgeS000G029082P01LogArgument = q11EdgeS000G029082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082P01LogArgument q11EdgeS000G029082P01LogK q11EdgeS000G029082P01LogPositive q11EdgeS000G029082P01LogValue q11EdgeS000G029082P01LogK_exact q11EdgeS000G029082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P01LogArgument = N3.frac (25801118059931288915026595991267505453511489) (6256403145115462223175162920807688006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6256403145115462223175162920807688006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6256403145115462223175162920807688006249999 rfl
  have hInt7 : (0 : Int) * 6256403145115462223175162920807688006250000 < (25801118059931288915026595991267505453511489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25801118059931288915026595991267505453511488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P01LogPositive.lo = N3.frac (48681302835) (34359738368) := rfl
  have hBridge10 : q11EdgeS000G029082P01LogPositive.hi = N3.frac (778900845361) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G029082P01LogValue.lo = N3.frac (48681302835) (34359738368) := rfl
  have hBridge12 : q11EdgeS000G029082P01LogValue.hi = N3.frac (778900845361) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (48681302835 : Int) * 34359738368 = (48681302835 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS000G029082P01LogPositive.lo = q11EdgeS000G029082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778900845361 : Int) * 549755813888 = (778900845361 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G029082P01LogPositive.hi = q11EdgeS000G029082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082P01AtanMagnitude : Rat := ((5077827585815607785567 : Rat) / 129557202275000000000)
def q11EdgeS000G029082P01AtanReduced : Rat := ((129557202275000000000 : Rat) / 5077827585815607785567)
def q11EdgeS000G029082P01AtanRatio : Rat := ((129557202275000000000 : Rat) / 5077827585815607785567)
def q11EdgeS000G029082P01AtanDown : Rat := ((28053266471 : Rat) / 1099511627776)
def q11EdgeS000G029082P01AtanUp : Rat := ((3506658309 : Rat) / 137438953472)
def q11EdgeS000G029082P01AtanIndex : Nat := 0
theorem q11EdgeS000G029082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082P01AtanArgument = q11EdgeS000G029082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082P01AtanArgument = N3.frac (5077827585815607785567) (129557202275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (129557202275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129557202274999999999 rfl
  have hInt5 : (0 : Int) * 129557202275000000000 ≤ (5077827585815607785567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077827585815607785567 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082P01AtanMagnitude = N3.frac (5077827585815607785567) (129557202275000000000) := rfl
  have hInt8 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077827585815607785567 : Int) * 129557202275000000000 = (5077827585815607785567 : Int) * 129557202275000000000 := rfl
  have hBridge11 : q11EdgeS000G029082P01AtanArgument = q11EdgeS000G029082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082P01AtanMagnitude = q11EdgeS000G029082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G029082P01AtanMagnitude = N3.frac (5077827585815607785567) (129557202275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (129557202275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129557202274999999999 rfl
  have hInt5 : (1 : Int) * 129557202275000000000 < (5077827585815607785567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4948270383540607785566 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5077827585815607785567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077827585815607785567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 129557202275000000000 * (5077827585815607785567 : Int) = (129557202275000000000 : Int) * 1 * (5077827585815607785567 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082P01AtanMagnitude) = N3.frac (129557202275000000000) (5077827585815607785567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082P01AtanReduced = N3.frac (129557202275000000000) (5077827585815607785567) := rfl
  have hInt14 : (5077827585815607785567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5077827585815607785567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (129557202275000000000 : Int) * 5077827585815607785567 = (129557202275000000000 : Int) * 5077827585815607785567 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082P01AtanMagnitude) = q11EdgeS000G029082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082P01AtanIndex_exact : atIdx q11EdgeS000G029082P01AtanReduced = q11EdgeS000G029082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G029082P01AtanReduced = N3.frac (129557202275000000000) (5077827585815607785567) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5077827585815607785567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5077827585815607785566 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (129557202275000000000 : Int) * 8 < (1 : Int) * 5077827585815607785567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4041369967615607785566 rfl
  have hBridge13 : q11EdgeS000G029082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082P01AtanIndex]
theorem q11EdgeS000G029082P01AtanRatio_exact : (q11EdgeS000G029082P01AtanReduced - (q11EdgeS000G029082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082P01AtanReduced * ((q11EdgeS000G029082P01AtanIndex : Rat) / 4)) = q11EdgeS000G029082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G029082P01AtanReduced = N3.frac (129557202275000000000) (5077827585815607785567) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5077827585815607785567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5077827585815607785567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((129557202275000000000 : Int) * 1 - (0 : Int) * 5077827585815607785567) * (5077827585815607785567 : Int) = (129557202275000000000 : Int) * 5077827585815607785567 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082P01AtanReduced - ((q11EdgeS000G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (129557202275000000000) (5077827585815607785567) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5077827585815607785567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129557202275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5077827585815607785567 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082P01AtanReduced * ((q11EdgeS000G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082P01AtanReduced * ((q11EdgeS000G029082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5077827585815607785567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5077827585815607785567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (129557202275000000000 : Int) * 1 * (5077827585815607785567 : Int) = (129557202275000000000 : Int) * 5077827585815607785567 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P01AtanReduced - ((q11EdgeS000G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P01AtanReduced * ((q11EdgeS000G029082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (129557202275000000000) (5077827585815607785567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082P01AtanRatio = N3.frac (129557202275000000000) (5077827585815607785567) := rfl
  have hInt35 : (5077827585815607785567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5077827585815607785567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (129557202275000000000 : Int) * 5077827585815607785567 = (129557202275000000000 : Int) * 5077827585815607785567 := rfl
  have hBridge38 : ((q11EdgeS000G029082P01AtanReduced - ((q11EdgeS000G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P01AtanReduced * ((q11EdgeS000G029082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082P01AtanDown_exact : rdn q11EdgeS000G029082P01AtanRatio = q11EdgeS000G029082P01AtanDown := by
  have hBridge1 : q11EdgeS000G029082P01AtanRatio = N3.frac (129557202275000000000) (5077827585815607785567) := rfl
  have hInt2 : 0 < (5077827585815607785567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28053266471 : Int) * 5077827585815607785567 ≤ (129557202275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4809875311066721175943 rfl
  have hInt4 : (129557202275000000000 : Int) * 1099511627776 < ((28053266471 : Int)+1) * 5077827585815607785567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267952274748886609623 rfl
  have hBridge5 : (rdn q11EdgeS000G029082P01AtanRatio) = N3.frac (28053266471) 1099511627776 := root129_rdn_cert (28053266471 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28053266471 : Int) * 1099511627776 = (28053266471 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082P01AtanRatio) = q11EdgeS000G029082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082P01AtanUp_exact : rup q11EdgeS000G029082P01AtanRatio = q11EdgeS000G029082P01AtanUp := by
  have hBridge1 : q11EdgeS000G029082P01AtanRatio = N3.frac (129557202275000000000) (5077827585815607785567) := rfl
  have hInt2 : 0 < (5077827585815607785567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28053266472 : Int)-1) * 5077827585815607785567 < (129557202275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4809875311066721175942 rfl
  have hInt4 : (129557202275000000000 : Int) * 1099511627776 ≤ (28053266472 : Int) * 5077827585815607785567 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267952274748886609624 rfl
  have hBridge5 : (rup q11EdgeS000G029082P01AtanRatio) = N3.frac (28053266472) 1099511627776 := root129_rup_cert (28053266472 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P01AtanUp = N3.frac (3506658309) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28053266472 : Int) * 137438953472 = (3506658309 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082P01AtanRatio) = q11EdgeS000G029082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082P01AtanH0 : Rat := ((8945555040518068496980553008993111211501399225824236749709581633737221403126859943747329232945651605733126457390462125328693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G029082P01AtanH1 : Rat := ((2466101869272736508355613252944058316707016525754054566589078921391857524954137053548419554208799867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G029082P01AtanH2 : Rat := ((1223855964421062513726578551762717692146078544424640282307501091777050350293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G029082P01AtanH3 : Rat := ((144615442744443044179485793267293138256248471776095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G029082P01AtanH4 : Rat := ((13291101143923684526623367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G029082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P01AtanP1 : Rat := ((786985759692932793841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G029082P01AtanP2 : Rat := ((619346585959462562874055677418293807533281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G029082P01AtanP3 : Rat := ((487416943464531948440299385964460635774625247602704935919322321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G029082P01AtanP4 : Rat := ((383590193539641949423356747374615016381546494107155860483632958393163528665922624961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G029082P01AtanP5 : Rat := ((301880019873554240654614027161112865858559226401766076791920144073819415331232288473068786443158173665201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G029082P01AtanP6 : Rat := ((237575276776306733684998620544889986590621615406348422778084976779287100451425005758464928035169359735990999289861799888827041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G029082P01AtanH6_exact : hsum (-q11EdgeS000G029082P01AtanDown ^ 2) 6 0 = q11EdgeS000G029082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge8 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (-786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082P01AtanH5_exact : hsum (-q11EdgeS000G029082P01AtanDown ^ 2) 5 1 = q11EdgeS000G029082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge8 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (-786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-786985759692932793841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH6)) = q11EdgeS000G029082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P01AtanDown ^ 2) 5 0 q11EdgeS000G029082P01AtanH6 q11EdgeS000G029082P01AtanH5 q11EdgeS000G029082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b76b4b88a2f017f1 : q11EdgeS000G029082P01AtanH4 = N3.frac (13291101143923684526623367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanH4_exact : hsum (-q11EdgeS000G029082P01AtanDown ^ 2) 4 2 = q11EdgeS000G029082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge8 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (-786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P01AtanH4 = N3.frac (13291101143923684526623367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b76b4b88a2f017f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-786985759692932793841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-786985759692932793841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH5) = N3.frac (-786985759692932793841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-786985759692932793841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291101143923684526623367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH5)) = N3.frac (13291101143923684526623367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291101143923684526623367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291101143923684526623367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH5)) = q11EdgeS000G029082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P01AtanDown ^ 2) 4 1 q11EdgeS000G029082P01AtanH5 q11EdgeS000G029082P01AtanH4 q11EdgeS000G029082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ab887eb2627cf07e : q11EdgeS000G029082P01AtanH3 = N3.frac (144615442744443044179485793267293138256248471776095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanH3_exact : hsum (-q11EdgeS000G029082P01AtanDown ^ 2) 3 3 = q11EdgeS000G029082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge8 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (-786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P01AtanH3 = N3.frac (144615442744443044179485793267293138256248471776095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab887eb2627cf07e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P01AtanH4 = N3.frac (13291101143923684526623367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b76b4b88a2f017f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-786985759692932793841 : Int) * (13291101143923684526623367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-10459907330906388954143595945554384241264282647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH4) = N3.frac (-10459907330906388954143595945554384241264282647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-10459907330906388954143595945554384241264282647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144615442744443044179485793267293138256248471776095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH4)) = N3.frac (144615442744443044179485793267293138256248471776095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144615442744443044179485793267293138256248471776095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144615442744443044179485793267293138256248471776095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH4)) = q11EdgeS000G029082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P01AtanDown ^ 2) 3 2 q11EdgeS000G029082P01AtanH4 q11EdgeS000G029082P01AtanH3 q11EdgeS000G029082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_599b00c5f8658cd1 : q11EdgeS000G029082P01AtanH2 = N3.frac (1223855964421062513726578551762717692146078544424640282307501091777050350293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanH2_exact : hsum (-q11EdgeS000G029082P01AtanDown ^ 2) 2 4 = q11EdgeS000G029082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge8 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (-786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P01AtanH2 = N3.frac (1223855964421062513726578551762717692146078544424640282307501091777050350293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_599b00c5f8658cd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P01AtanH3 = N3.frac (144615442744443044179485793267293138256248471776095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab887eb2627cf07e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-786985759692932793841 : Int) * (144615442744443044179485793267293138256248471776095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-113810294071565334929323250424967864473559222032731134154401143747030895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH3) = N3.frac (-113810294071565334929323250424967864473559222032731134154401143747030895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-113810294071565334929323250424967864473559222032731134154401143747030895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223855964421062513726578551762717692146078544424640282307501091777050350293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH3)) = N3.frac (1223855964421062513726578551762717692146078544424640282307501091777050350293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223855964421062513726578551762717692146078544424640282307501091777050350293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223855964421062513726578551762717692146078544424640282307501091777050350293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH3)) = q11EdgeS000G029082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P01AtanDown ^ 2) 2 3 q11EdgeS000G029082P01AtanH3 q11EdgeS000G029082P01AtanH2 q11EdgeS000G029082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2ed14b7746f3bbae : q11EdgeS000G029082P01AtanH1 = N3.frac (2466101869272736508355613252944058316707016525754054566589078921391857524954137053548419554208799867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanH1_exact : hsum (-q11EdgeS000G029082P01AtanDown ^ 2) 1 5 = q11EdgeS000G029082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge8 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (-786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P01AtanH1 = N3.frac (2466101869272736508355613252944058316707016525754054566589078921391857524954137053548419554208799867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ed14b7746f3bbae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P01AtanH2 = N3.frac (1223855964421062513726578551762717692146078544424640282307501091777050350293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_599b00c5f8658cd1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-786985759692932793841 : Int) * (1223855964421062513726578551762717692146078544424640282307501091777050350293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-963157215914636810636817681774375659107197567879382699754135642806258322502781728101656202945413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH2) = N3.frac (-963157215914636810636817681774375659107197567879382699754135642806258322502781728101656202945413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-963157215914636810636817681774375659107197567879382699754135642806258322502781728101656202945413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466101869272736508355613252944058316707016525754054566589078921391857524954137053548419554208799867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH2)) = N3.frac (2466101869272736508355613252944058316707016525754054566589078921391857524954137053548419554208799867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466101869272736508355613252944058316707016525754054566589078921391857524954137053548419554208799867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466101869272736508355613252944058316707016525754054566589078921391857524954137053548419554208799867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH2)) = q11EdgeS000G029082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P01AtanDown ^ 2) 1 4 q11EdgeS000G029082P01AtanH2 q11EdgeS000G029082P01AtanH1 q11EdgeS000G029082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1243df9fdeda1195 : q11EdgeS000G029082P01AtanH0 = N3.frac (8945555040518068496980553008993111211501399225824236749709581633737221403126859943747329232945651605733126457390462125328693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanH0_exact : hsum (-q11EdgeS000G029082P01AtanDown ^ 2) 0 6 = q11EdgeS000G029082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge8 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (-786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P01AtanH0 = N3.frac (8945555040518068496980553008993111211501399225824236749709581633737221403126859943747329232945651605733126457390462125328693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1243df9fdeda1195
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P01AtanH1 = N3.frac (2466101869272736508355613252944058316707016525754054566589078921391857524954137053548419554208799867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2ed14b7746f3bbae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-786985759692932793841 : Int) * (2466101869272736508355613252944058316707016525754054566589078921391857524954137053548419554208799867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1940787053069766177206921997324933051031346329022722248653036676122607161494795644391916170025980192278033495107939219147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH1) = N3.frac (-1940787053069766177206921997324933051031346329022722248653036676122607161494795644391916170025980192278033495107939219147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1940787053069766177206921997324933051031346329022722248653036676122607161494795644391916170025980192278033495107939219147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945555040518068496980553008993111211501399225824236749709581633737221403126859943747329232945651605733126457390462125328693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH1)) = N3.frac (8945555040518068496980553008993111211501399225824236749709581633737221403126859943747329232945651605733126457390462125328693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945555040518068496980553008993111211501399225824236749709581633737221403126859943747329232945651605733126457390462125328693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945555040518068496980553008993111211501399225824236749709581633737221403126859943747329232945651605733126457390462125328693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P01AtanDown ^ 2)) * q11EdgeS000G029082P01AtanH1)) = q11EdgeS000G029082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P01AtanDown ^ 2) 0 5 q11EdgeS000G029082P01AtanH1 q11EdgeS000G029082P01AtanH0 q11EdgeS000G029082P01AtanH1_exact hBridge33
theorem q11EdgeS000G029082P01AtanP0_exact : (q11EdgeS000G029082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G029082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0d1eeb0b95fc76c3 : q11EdgeS000G029082P01AtanP1 = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanP1_exact : (q11EdgeS000G029082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G029082P01AtanP1 = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d1eeb0b95fc76c3
  have hBridge2 : q11EdgeS000G029082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge10 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (786985759692932793841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P01AtanP0 * (q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (786985759692932793841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (786985759692932793841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P01AtanP0 * (q11EdgeS000G029082P01AtanDown ^ 2)) = q11EdgeS000G029082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01AtanDown ^ 2) 0 q11EdgeS000G029082P01AtanP0 q11EdgeS000G029082P01AtanP1 q11EdgeS000G029082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a43d169a7c9219ef : q11EdgeS000G029082P01AtanP2 = N3.frac (619346585959462562874055677418293807533281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanP2_exact : (q11EdgeS000G029082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G029082P01AtanP2 = N3.frac (619346585959462562874055677418293807533281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a43d169a7c9219ef
  have hBridge2 : q11EdgeS000G029082P01AtanP1 = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d1eeb0b95fc76c3
  have hBridge3 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge10 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (786985759692932793841 : Int) * (786985759692932793841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (619346585959462562874055677418293807533281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P01AtanP1 * (q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (619346585959462562874055677418293807533281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (619346585959462562874055677418293807533281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (619346585959462562874055677418293807533281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P01AtanP1 * (q11EdgeS000G029082P01AtanDown ^ 2)) = q11EdgeS000G029082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01AtanDown ^ 2) 1 q11EdgeS000G029082P01AtanP1 q11EdgeS000G029082P01AtanP2 q11EdgeS000G029082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fa6987dc9933dc0f : q11EdgeS000G029082P01AtanP3 = N3.frac (487416943464531948440299385964460635774625247602704935919322321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanP3_exact : (q11EdgeS000G029082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G029082P01AtanP3 = N3.frac (487416943464531948440299385964460635774625247602704935919322321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa6987dc9933dc0f
  have hBridge2 : q11EdgeS000G029082P01AtanP2 = N3.frac (619346585959462562874055677418293807533281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a43d169a7c9219ef
  have hBridge3 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge10 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (619346585959462562874055677418293807533281 : Int) * (786985759692932793841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (487416943464531948440299385964460635774625247602704935919322321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P01AtanP2 * (q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (487416943464531948440299385964460635774625247602704935919322321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (487416943464531948440299385964460635774625247602704935919322321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (487416943464531948440299385964460635774625247602704935919322321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P01AtanP2 * (q11EdgeS000G029082P01AtanDown ^ 2)) = q11EdgeS000G029082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01AtanDown ^ 2) 2 q11EdgeS000G029082P01AtanP2 q11EdgeS000G029082P01AtanP3 q11EdgeS000G029082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_25188c3fc5013a1c : q11EdgeS000G029082P01AtanP4 = N3.frac (383590193539641949423356747374615016381546494107155860483632958393163528665922624961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanP4_exact : (q11EdgeS000G029082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G029082P01AtanP4 = N3.frac (383590193539641949423356747374615016381546494107155860483632958393163528665922624961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_25188c3fc5013a1c
  have hBridge2 : q11EdgeS000G029082P01AtanP3 = N3.frac (487416943464531948440299385964460635774625247602704935919322321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa6987dc9933dc0f
  have hBridge3 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge10 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (487416943464531948440299385964460635774625247602704935919322321 : Int) * (786985759692932793841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (383590193539641949423356747374615016381546494107155860483632958393163528665922624961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P01AtanP3 * (q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (383590193539641949423356747374615016381546494107155860483632958393163528665922624961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (383590193539641949423356747374615016381546494107155860483632958393163528665922624961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (383590193539641949423356747374615016381546494107155860483632958393163528665922624961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P01AtanP3 * (q11EdgeS000G029082P01AtanDown ^ 2)) = q11EdgeS000G029082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01AtanDown ^ 2) 3 q11EdgeS000G029082P01AtanP3 q11EdgeS000G029082P01AtanP4 q11EdgeS000G029082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e157571cba48a597 : q11EdgeS000G029082P01AtanP5 = N3.frac (301880019873554240654614027161112865858559226401766076791920144073819415331232288473068786443158173665201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanP5_exact : (q11EdgeS000G029082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G029082P01AtanP5 = N3.frac (301880019873554240654614027161112865858559226401766076791920144073819415331232288473068786443158173665201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e157571cba48a597
  have hBridge2 : q11EdgeS000G029082P01AtanP4 = N3.frac (383590193539641949423356747374615016381546494107155860483632958393163528665922624961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_25188c3fc5013a1c
  have hBridge3 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge10 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (383590193539641949423356747374615016381546494107155860483632958393163528665922624961 : Int) * (786985759692932793841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (301880019873554240654614027161112865858559226401766076791920144073819415331232288473068786443158173665201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P01AtanP4 * (q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (301880019873554240654614027161112865858559226401766076791920144073819415331232288473068786443158173665201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301880019873554240654614027161112865858559226401766076791920144073819415331232288473068786443158173665201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (301880019873554240654614027161112865858559226401766076791920144073819415331232288473068786443158173665201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P01AtanP4 * (q11EdgeS000G029082P01AtanDown ^ 2)) = q11EdgeS000G029082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01AtanDown ^ 2) 4 q11EdgeS000G029082P01AtanP4 q11EdgeS000G029082P01AtanP5 q11EdgeS000G029082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_512e485972cf0aca : q11EdgeS000G029082P01AtanP6 = N3.frac (237575276776306733684998620544889986590621615406348422778084976779287100451425005758464928035169359735990999289861799888827041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanP6_exact : (q11EdgeS000G029082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G029082P01AtanP6 = N3.frac (237575276776306733684998620544889986590621615406348422778084976779287100451425005758464928035169359735990999289861799888827041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_512e485972cf0aca
  have hBridge2 : q11EdgeS000G029082P01AtanP5 = N3.frac (301880019873554240654614027161112865858559226401766076791920144073819415331232288473068786443158173665201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e157571cba48a597
  have hBridge3 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28053266471 : Int) * (28053266471 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (786985759692932793841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P01AtanDown ^ 2) = (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanDown) := pow_two q11EdgeS000G029082P01AtanDown
  have hBridge10 : (q11EdgeS000G029082P01AtanDown ^ 2) = N3.frac (786985759692932793841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301880019873554240654614027161112865858559226401766076791920144073819415331232288473068786443158173665201 : Int) * (786985759692932793841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (237575276776306733684998620544889986590621615406348422778084976779287100451425005758464928035169359735990999289861799888827041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P01AtanP5 * (q11EdgeS000G029082P01AtanDown ^ 2)) = N3.frac (237575276776306733684998620544889986590621615406348422778084976779287100451425005758464928035169359735990999289861799888827041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237575276776306733684998620544889986590621615406348422778084976779287100451425005758464928035169359735990999289861799888827041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (237575276776306733684998620544889986590621615406348422778084976779287100451425005758464928035169359735990999289861799888827041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P01AtanP5 * (q11EdgeS000G029082P01AtanDown ^ 2)) = q11EdgeS000G029082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P01AtanDown ^ 2) 5 q11EdgeS000G029082P01AtanP5 q11EdgeS000G029082P01AtanP6 q11EdgeS000G029082P01AtanP5_exact hBridge19
def q11EdgeS000G029082P01AtanSeries : QI := ⟨((3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449 : Rat) / (45045 * 2 ^ 520)), ((3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G029082P01AtanShifted : QI := ⟨((3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449 : Rat) / (45045 * 2 ^ 520)), ((3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G029082P01AtanPositive : QI := ⟨((4557049314983800669841669180863984673253688220125666586353569153767701993864460728741235516267091412389608218172118722330049501695185141494573461408321589864433087004290530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4557049314986482767548811680806956677125860766200638215879969867502249975706867186281073919198086566717461920358305056475160239747961240156732816510133719585969599241094218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G029082P01AtanValue : QI := ⟨((212382705587 : Rat) / 137438953472), ((849530822349 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c52b5604ff992b3f : q11EdgeS000G029082P01AtanSeries.lo = N3.frac (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c3ef8686b12fb3e : q11EdgeS000G029082P01AtanSeries.hi = N3.frac (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanSeries_exact : atser q11EdgeS000G029082P01AtanRatio = q11EdgeS000G029082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082P01AtanRatio q11EdgeS000G029082P01AtanDown q11EdgeS000G029082P01AtanUp q11EdgeS000G029082P01AtanH0 q11EdgeS000G029082P01AtanP6 q11EdgeS000G029082P01AtanSeries
    q11EdgeS000G029082P01AtanDown_exact q11EdgeS000G029082P01AtanUp_exact q11EdgeS000G029082P01AtanH0_exact q11EdgeS000G029082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P01AtanDown = N3.frac (28053266471) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082P01AtanUp = N3.frac (3506658309) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G029082P01AtanH0 = N3.frac (8945555040518068496980553008993111211501399225824236749709581633737221403126859943747329232945651605733126457390462125328693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1243df9fdeda1195
  have hBridge7 : q11EdgeS000G029082P01AtanP6 = N3.frac (237575276776306733684998620544889986590621615406348422778084976779287100451425005758464928035169359735990999289861799888827041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_512e485972cf0aca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28053266471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28053266471 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28053266471 : Int) * (8945555040518068496980553008993111211501399225824236749709581633737221403126859943747329232945651605733126457390462125328693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (250952039282650577436025912466224608219586392471400418149793825433157795613042314619439897266392396756360427821114861295678823191152403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanH0) = N3.frac (250952039282650577436025912466224608219586392471400418149793825433157795613042314619439897266392396756360427821114861295678823191152403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28053266471 : Int) * (237575276776306733684998620544889986590621615406348422778084976779287100451425005758464928035169359735990999289861799888827041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6664762546327310659296898077413214011206324966526771249264183952671188382376770078214926090078444508288213712336064841044943156803442311 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanP6) = N3.frac (6664762546327310659296898077413214011206324966526771249264183952671188382376770078214926090078444508288213712336064841044943156803442311) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6664762546327310659296898077413214011206324966526771249264183952671188382376770078214926090078444508288213712336064841044943156803442311 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6664762546327310659296898077413214011206324966526771249264183952671188382376770078214926090078444508288213712336064841044943156803442311 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanP6) / (13 : Rat)) = N3.frac (6664762546327310659296898077413214011206324966526771249264183952671188382376770078214926090078444508288213712336064841044943156803442311) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((250952039282650577436025912466224608219586392471400418149793825433157795613042314619439897266392396756360427821114861295678823191152403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6664762546327310659296898077413214011206324966526771249264183952671188382376770078214926090078444508288213712336064841044943156803442311 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanH0) - ((q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanP6) / (13 : Rat))) = N3.frac (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((250952039282650577436025912466224608219586392471400418149793825433157795613042314619439897266392396756360427821114861295678823191152403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6664762546327310659296898077413214011206324966526771249264183952671188382376770078214926090078444508288213712336064841044943156803442311 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3943971197058632565989466499581616839433367291447844297687042335184117029496413675853590924531169364420150050231975589832942022494192216280825813766248625039679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanH0) + ((q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanP6) / (13 : Rat))) = N3.frac (3943971197058632565989466499581616839433367291447844297687042335184117029496413675853590924531169364420150050231975589832942022494192216280825813766248625039679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3506658309 : Int) * 1099511627776 - (28053266471 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G029082P01AtanUp - q11EdgeS000G029082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3943971197058632565989466499581616839433367291447844297687042335184117029496413675853590924531169364420150050231975589832942022494192216280825813766248625039679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanH0) + ((q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P01AtanUp - q11EdgeS000G029082P01AtanDown)) = N3.frac (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082P01AtanSeries.lo = N3.frac (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c52b5604ff992b3f
  have hBridge52 : q11EdgeS000G029082P01AtanSeries.hi = N3.frac (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c3ef8686b12fb3e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanH0) - ((q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanP6) / (13 : Rat))) = q11EdgeS000G029082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanH0) + ((q11EdgeS000G029082P01AtanDown * q11EdgeS000G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P01AtanUp - q11EdgeS000G029082P01AtanDown)) = q11EdgeS000G029082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7d81a1c235c278f8 : q11EdgeS000G029082P01AtanShifted.lo = N3.frac (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_770e601592ec2f85 : q11EdgeS000G029082P01AtanShifted.hi = N3.frac (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanShifted_exact : atanS q11EdgeS000G029082P01AtanReduced = q11EdgeS000G029082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082P01AtanReduced q11EdgeS000G029082P01AtanRatio q11EdgeS000G029082P01AtanIndex q11EdgeS000G029082P01AtanSeries q11EdgeS000G029082P01AtanShifted
    q11EdgeS000G029082P01AtanIndex_exact q11EdgeS000G029082P01AtanRatio_exact q11EdgeS000G029082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P01AtanSeries.lo = N3.frac (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c52b5604ff992b3f
  have hBridge5 : q11EdgeS000G029082P01AtanSeries.hi = N3.frac (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c3ef8686b12fb3e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082P01AtanSeries.lo) = N3.frac (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082P01AtanSeries.hi) = N3.frac (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082P01AtanShifted.lo = N3.frac (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d81a1c235c278f8
  have hBridge17 : q11EdgeS000G029082P01AtanShifted.hi = N3.frac (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_770e601592ec2f85
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082P01AtanSeries.lo) = q11EdgeS000G029082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082P01AtanSeries.hi) = q11EdgeS000G029082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a8ff2e9545b51cf9 : q11EdgeS000G029082P01AtanPositive.lo = N3.frac (4557049314983800669841669180863984673253688220125666586353569153767701993864460728741235516267091412389608218172118722330049501695185141494573461408321589864433087004290530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7320035cbe5127f3 : q11EdgeS000G029082P01AtanPositive.hi = N3.frac (4557049314986482767548811680806956677125860766200638215879969867502249975706867186281073919198086566717461920358305056475160239747961240156732816510133719585969599241094218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P01AtanPositive_exact : atanP q11EdgeS000G029082P01AtanMagnitude = q11EdgeS000G029082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082P01AtanMagnitude q11EdgeS000G029082P01AtanReduced q11EdgeS000G029082P01AtanShifted q11EdgeS000G029082P01AtanPositive
    q11EdgeS000G029082P01AtanReduced_exact q11EdgeS000G029082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P01AtanMagnitude = N3.frac (5077827585815607785567) (129557202275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (129557202275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129557202274999999999 rfl
  have hInt7 : (1 : Int) * 129557202275000000000 < (5077827585815607785567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4948270383540607785566 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082P01AtanShifted.lo = N3.frac (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d81a1c235c278f8
  have hBridge24 : q11EdgeS000G029082P01AtanShifted.hi = N3.frac (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_770e601592ec2f85
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3943971197199251729438450369644200886649400467690289901023385960674567754742738545828727266889488552832645046072869993945305783822517670345299354577870466017599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4557049314983800669841669180863984673253688220125666586353569153767701993864460728741235516267091412389608218172118722330049501695185141494573461408321589864433087004290530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P01AtanShifted.hi) = N3.frac (4557049314983800669841669180863984673253688220125666586353569153767701993864460728741235516267091412389608218172118722330049501695185141494573461408321589864433087004290530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3943971197058632565943279695135568576564439787771370724589382503166086504739012881061579589041298347778120612427731969390504701467703286932384357689600769824449 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4557049314986482767548811680806956677125860766200638215879969867502249975706867186281073919198086566717461920358305056475160239747961240156732816510133719585969599241094218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P01AtanShifted.lo) = N3.frac (4557049314986482767548811680806956677125860766200638215879969867502249975706867186281073919198086566717461920358305056475160239747961240156732816510133719585969599241094218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082P01AtanPositive.lo = N3.frac (4557049314983800669841669180863984673253688220125666586353569153767701993864460728741235516267091412389608218172118722330049501695185141494573461408321589864433087004290530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8ff2e9545b51cf9
  have hBridge46 : q11EdgeS000G029082P01AtanPositive.hi = N3.frac (4557049314986482767548811680806956677125860766200638215879969867502249975706867186281073919198086566717461920358305056475160239747961240156732816510133719585969599241094218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7320035cbe5127f3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4557049314983800669841669180863984673253688220125666586353569153767701993864460728741235516267091412389608218172118722330049501695185141494573461408321589864433087004290530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4557049314983800669841669180863984673253688220125666586353569153767701993864460728741235516267091412389608218172118722330049501695185141494573461408321589864433087004290530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P01AtanShifted.hi) = q11EdgeS000G029082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4557049314986482767548811680806956677125860766200638215879969867502249975706867186281073919198086566717461920358305056475160239747961240156732816510133719585969599241094218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4557049314986482767548811680806956677125860766200638215879969867502249975706867186281073919198086566717461920358305056475160239747961240156732816510133719585969599241094218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P01AtanShifted.lo) = q11EdgeS000G029082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082P01AtanValue_exact : atanI q11EdgeS000G029082P01AtanArgument = q11EdgeS000G029082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082P01AtanArgument q11EdgeS000G029082P01AtanMagnitude q11EdgeS000G029082P01AtanPositive q11EdgeS000G029082P01AtanValue
    q11EdgeS000G029082P01AtanMagnitude_exact q11EdgeS000G029082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P01AtanArgument = N3.frac (5077827585815607785567) (129557202275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (129557202275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129557202274999999999 rfl
  have hInt7 : (0 : Int) * 129557202275000000000 ≤ (5077827585815607785567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077827585815607785567 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P01AtanPositive.lo = N3.frac (4557049314983800669841669180863984673253688220125666586353569153767701993864460728741235516267091412389608218172118722330049501695185141494573461408321589864433087004290530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8ff2e9545b51cf9
  have hBridge10 : q11EdgeS000G029082P01AtanPositive.hi = N3.frac (4557049314986482767548811680806956677125860766200638215879969867502249975706867186281073919198086566717461920358305056475160239747961240156732816510133719585969599241094218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7320035cbe5127f3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1699061644696 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4557049314983800669841669180863984673253688220125666586353569153767701993864460728741235516267091412389608218172118722330049501695185141494573461408321589864433087004290530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 346164307913813473649883919260244358988260983037284994291617999094518767649177217152934616080120536613304581525375394903185877826205129784410758385645533120112748749737951232 rfl
  have hInt13 : (4557049314983800669841669180863984673253688220125666586353569153767701993864460728741235516267091412389608218172118722330049501695185141494573461408321589864433087004290530557 : Int) * 1099511627776 < ((1699061644696 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2602833290739820737044998678611739717243711836242912074553879194423288169531794089341403410096286518563929232205143473069017948595983020817332912119623305279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G029082P01AtanPositive.lo) = N3.frac (1699061644696) 1099511627776 := root129_rdn_cert (1699061644696 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1699061644698 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4557049314986482767548811680806956677125860766200638215879969867502249975706867186281073919198086566717461920358305056475160239747961240156732816510133719585969599241094218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 346164325094706716842136470077271447186704277349160650167172288696727465109756685313248128490468748557736845331813515115574887101625402282532045348256868025878453218101428223 rfl
  have hInt17 : (4557049314986482767548811680806956677125860766200638215879969867502249975706867186281073919198086566717461920358305056475160239747961240156732816510133719585969599241094218499 : Int) * 1099511627776 ≤ (1699061644698 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2602833273558927493852746127794712629045268541931036418678324904821079472071214621181089897685938306619496968398705352856628939320562748319211625157011970374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G029082P01AtanPositive.hi) = N3.frac (1699061644698) 1099511627776 := root129_rup_cert (1699061644698 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082P01AtanValue.lo = N3.frac (212382705587) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G029082P01AtanValue.hi = N3.frac (849530822349) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699061644696 : Int) * 137438953472 = (212382705587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082P01AtanPositive.lo) = q11EdgeS000G029082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699061644698 : Int) * 549755813888 = (849530822349 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082P01AtanPositive.hi) = q11EdgeS000G029082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082P01 : EV := ⟨⟨((-562863986661 : Rat) / 1099511627776), ((-281431993329 : Rat) / 549755813888)⟩, ⟨((48681302835 : Rat) / 68719476736), ((778900845361 : Rat) / 1099511627776)⟩, ⟨((212382705587 : Rat) / 137438953472), ((849530822349 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G029082P01AtU_exact : edge q11EdgeS000G029082P01U q11EdgeS000G029082Y = q11EdgeS000G029082P01 := by
  refine q11Edge082_exact q11EdgeS000G029082P01U q11EdgeS000G029082Y q11EdgeS000G029082P01LogArgument q11EdgeS000G029082P01AtanArgument q11EdgeS000G029082P01LogValue q11EdgeS000G029082P01AtanValue q11EdgeS000G029082P01
    q11EdgeS000G029082P01LogArgument_exact q11EdgeS000G029082P01AtanArgument_exact q11EdgeS000G029082P01LogValue_exact q11EdgeS000G029082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P01U = N3.frac (5077827585815607785567) (2501280301188865602500) := rfl
  have hBridge5 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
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
  have hInt17 : 0 < (2501280301188865602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2501280301188865602499 rfl
  have hInt18 : (0 : Int) * 2501280301188865602500 ≤ (5077827585815607785567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077827585815607785567 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082P01LogValue.lo = N3.frac (48681302835) (34359738368) := rfl
  have hBridge25 : q11EdgeS000G029082P01LogValue.hi = N3.frac (778900845361) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (48681302835 : Int) * (68719476736 : Int) = (48681302835 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.lo) = N3.frac (48681302835) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778900845361 : Int) * (1099511627776 : Int) = (778900845361 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.hi) = N3.frac (778900845361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082P01AtanValue.lo = N3.frac (212382705587) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G029082P01AtanValue.hi = N3.frac (849530822349) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((48681302835 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-20038173901 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.lo) - (1 : Rat)) = N3.frac (-20038173901) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171886673467763322913229373440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5077827585815607785567 : Int) * (-20038173901 : Int) * (171886673467763322913229373440000 : Int) = (-101750392203868149727201063886867 : Int) * 2501280301188865602500 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS000G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.lo) - (1 : Rat))) = N3.frac (-101750392203868149727201063886867) (171886673467763322913229373440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074291709173520768207683584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (212382705587 : Int) * (1074291709173520768207683584 : Int) = (85986591085771036282578125 : Int) * 1000512120475546241 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082P01AtanValue.lo) = N3.frac (85986591085771036282578125) (1074291709173520768207683584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171886673467763322913229373440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074291709173520768207683584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171886673467763322913229373440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101750392203868149727201063886867 : Int) * 1074291709173520768207683584 + (85986591085771036282578125 : Int) * 171886673467763322913229373440000) * (171886673467763322913229373440000 : Int) = (-87992537630144783921988563886867 : Int) * 171886673467763322913229373440000 * 1074291709173520768207683584 := rfl
  have hBridge57 : ((q11EdgeS000G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P01AtanValue.lo)) = N3.frac (-87992537630144783921988563886867) (171886673467763322913229373440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778900845361 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320610782415 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320610782415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550037355096842633322333995008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5077827585815607785567 : Int) * (-320610782415 : Int) * (550037355096842633322333995008000 : Int) = (-325601255051362513609880282880861 : Int) * 2501280301188865602500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.hi) - (1 : Rat))) = N3.frac (-325601255051362513609880282880861) (550037355096842633322333995008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (849530822349 : Int) * (4297166836694083072830734336 : Int) = (343946364343489011387421875 : Int) * 1000512120475546241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082P01AtanValue.hi) = N3.frac (343946364343489011387421875) (4297166836694083072830734336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550037355096842633322333995008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550037355096842633322333995008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-325601255051362513609880282880861 : Int) * 4297166836694083072830734336 + (343946364343489011387421875 : Int) * 550037355096842633322333995008000) * (550037355096842633322333995008000 : Int) = (-281576120415395920152290282880861 : Int) * 550037355096842633322333995008000 * 4297166836694083072830734336 := rfl
  have hBridge77 : ((q11EdgeS000G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P01AtanValue.hi)) = N3.frac (-281576120415395920152290282880861) (550037355096842633322333995008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171886673467763322913229373440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-562863986661 : Int) * 171886673467763322913229373440000 ≤ (-87992537630144783921988563886867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101372785115534434259843005022208 rfl
  have hInt80 : (-87992537630144783921988563886867 : Int) * 1099511627776 < ((-562863986661 : Int)+1) * 171886673467763322913229373440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70513888352228888653386368417791 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P01AtanValue.lo))) = N3.frac (-562863986661) 1099511627776 := root129_rdn_cert (-562863986661 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550037355096842633322333995008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-562863986658 : Int)-1) * 550037355096842633322333995008000 < (-281576120415395920152290282880861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397924157210619868122099811876863 rfl
  have hInt84 : (-281576120415395920152290282880861 : Int) * 1099511627776 ≤ (-562863986658 : Int) * 550037355096842633322333995008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152113197886222765200234183131136 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P01AtanValue.hi))) = N3.frac (-562863986658) 1099511627776 := root129_rup_cert (-562863986658 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082P01.g.lo = N3.frac (-562863986661) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-562863986661 : Int) * 1099511627776 = (-562863986661 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P01AtanValue.lo))) = q11EdgeS000G029082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082P01.g.hi = N3.frac (-281431993329) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-562863986658 : Int) * 549755813888 = (-281431993329 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P01AtanValue.hi))) = q11EdgeS000G029082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082P01.l.lo = N3.frac (48681302835) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (48681302835 : Int) * 68719476736 = (48681302835 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.lo) = q11EdgeS000G029082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082P01.l.hi = N3.frac (778900845361) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778900845361 : Int) * 1099511627776 = (778900845361 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P01LogValue.hi) = q11EdgeS000G029082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082P01.a.lo = N3.frac (212382705587) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212382705587 : Int) * 137438953472 = (212382705587 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G029082P01AtanValue.lo = q11EdgeS000G029082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082P01.a.hi = N3.frac (849530822349) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849530822349 : Int) * 549755813888 = (849530822349 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G029082P01AtanValue.hi = q11EdgeS000G029082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082P01_exact : edge (q11EdgeS000G029082X - pinnedEdge 1) q11EdgeS000G029082Y = q11EdgeS000G029082P01 := by
  rw [q11EdgeS000G029082P01U_exact]
  exact q11EdgeS000G029082P01AtU_exact

end Li2Lean.P0.Q11Data
end
