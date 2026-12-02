/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082F03U : Rat := ((30893608900505703549 : Rat) / 5495913327066005000)
def q11EdgeS004G015082F03LogArgument : Rat := ((970114104331081186362149364529471195401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082F03AtanArgument : Rat := ((10297869633501901183 : Rat) / 1320733526562500000)
theorem q11EdgeS004G015082F03U_exact : q11EdgeS004G015082X + frequencyEdge 3 = q11EdgeS004G015082F03U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 2 + (7 : Int) * 5495913327066005000) * (5495913327066005000 : Int) = (30893608900505703549 : Int) * 5495913327066005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G015082X + frequencyEdge 3) = N3.frac (30893608900505703549) (5495913327066005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082F03U = N3.frac (30893608900505703549) (5495913327066005000) := rfl
  have hInt9 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30893608900505703549 : Int) * 5495913327066005000 = (30893608900505703549 : Int) * 5495913327066005000 := rfl
  have hBridge12 : (q11EdgeS004G015082X + frequencyEdge 3) = q11EdgeS004G015082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082F03LogArgument_exact : q11EdgeS004G015082F03U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082F03LogArgument := by
  have hBridge1 : q11EdgeS004G015082F03U = N3.frac (30893608900505703549) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30893608900505703549 : Int) * (30893608900505703549 : Int) * (30205063298621724447301626660025000000 : Int) = (954415070897405225324551708279471195401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082F03U * q11EdgeS004G015082F03U) = N3.frac (954415070897405225324551708279471195401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03U ^ 2) = (q11EdgeS004G015082F03U * q11EdgeS004G015082F03U) := pow_two q11EdgeS004G015082F03U
  have hBridge8 : (q11EdgeS004G015082F03U ^ 2) = N3.frac (954415070897405225324551708279471195401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((954415070897405225324551708279471195401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (970114104331081186362149364529471195401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082F03U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (970114104331081186362149364529471195401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082F03LogArgument = N3.frac (970114104331081186362149364529471195401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (970114104331081186362149364529471195401 : Int) * 30205063298621724447301626660025000000 = (970114104331081186362149364529471195401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082F03U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082F03AtanArgument_exact : q11EdgeS004G015082F03U / q11EdgeS004G015082Y = q11EdgeS004G015082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G015082F03U = N3.frac (30893608900505703549) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30893608900505703549 : Int) * 1099182665413201 * (1320733526562500000 : Int) = (10297869633501901183 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082F03U / q11EdgeS004G015082Y) = N3.frac (10297869633501901183) (1320733526562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082F03AtanArgument = N3.frac (10297869633501901183) (1320733526562500000) := rfl
  have hInt10 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10297869633501901183 : Int) * 1320733526562500000 = (10297869633501901183 : Int) * 1320733526562500000 := rfl
  have hBridge13 : (q11EdgeS004G015082F03U / q11EdgeS004G015082Y) = q11EdgeS004G015082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082F03LogK : Int := 5
def q11EdgeS004G015082F03LogDown : Rat := ((1103552291295 : Rat) / 1099511627776)
def q11EdgeS004G015082F03LogUp : Rat := ((34486009103 : Rat) / 34359738368)
def q11EdgeS004G015082F03LogY : Rat := ((4040663519 : Rat) / 2203063919071)
theorem q11EdgeS004G015082F03LogK_exact : logRed q11EdgeS004G015082F03LogArgument = q11EdgeS004G015082F03LogK := by
  have hBridge1 : q11EdgeS004G015082F03LogArgument = N3.frac (970114104331081186362149364529471195401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14724305450018594773260070604479035399 : Int) * 970114104331081186362149364529471195401 + (472909334846315178667830159939233949277 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082F03LogArgument.num = (970114104331081186362149364529471195401 : Int) ∧ q11EdgeS004G015082F03LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (-14724305450018594773260070604479035399) (472909334846315178667830159939233949277) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 970114104331081186362149364529471195401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (970114104331081186362149364529471195401 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 970114104331081186362149364529471195401 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 30205063298621724447301626660025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30205063298621724447301626660025000000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30205063298621724447301626660025000000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (966562025555895182313652053120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (970114104331081186362149364529471195401 : Int) * 1 * (966562025555895182313652053120800000000 : Int) = (970114104331081186362149364529471195401 : Int) * 30205063298621724447301626660025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082F03LogArgument / pow2z (5 : Int)) = N3.frac (970114104331081186362149364529471195401) (966562025555895182313652053120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (966562025555895182313652053120800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966562025555895182313652053120799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (970114104331081186362149364529471195401 : Int) * 3 ≤ (4 : Int) * 966562025555895182313652053120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 955905789230337170168160118894786413797 rfl
  have hBridge42 : (q11EdgeS004G015082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (966562025555895182313652053120800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966562025555895182313652053120799999999 rfl
  have hInt45 : (2 : Int) * 966562025555895182313652053120800000000 ≤ (970114104331081186362149364529471195401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 977218261881453194459143987346813586203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 124 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G015082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 970114104331081186362149364529471195401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G015082F03LogDown_exact : rdn (q11EdgeS004G015082F03LogArgument / pow2z q11EdgeS004G015082F03LogK) = q11EdgeS004G015082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G015082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F03LogArgument = N3.frac (970114104331081186362149364529471195401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966562025555895182313652053120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (970114104331081186362149364529471195401 : Int) * 1 * (966562025555895182313652053120800000000 : Int) = (970114104331081186362149364529471195401 : Int) * 30205063298621724447301626660025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F03LogArgument / pow2z q11EdgeS004G015082F03LogK) = N3.frac (970114104331081186362149364529471195401) (966562025555895182313652053120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (966562025555895182313652053120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1103552291295 : Int) * 966562025555895182313652053120800000000 ≤ (970114104331081186362149364529471195401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 578892309973577047002974956422075058176 rfl
  have hInt18 : (970114104331081186362149364529471195401 : Int) * 1099511627776 < ((1103552291295 : Int)+1) * 966562025555895182313652053120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387669715582318135310677096698724941823 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082F03LogArgument / pow2z q11EdgeS004G015082F03LogK)) = N3.frac (1103552291295) 1099511627776 := root129_rdn_cert (1103552291295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082F03LogDown = N3.frac (1103552291295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1103552291295 : Int) * 1099511627776 = (1103552291295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082F03LogArgument / pow2z q11EdgeS004G015082F03LogK)) = q11EdgeS004G015082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082F03LogUp_exact : rup (q11EdgeS004G015082F03LogArgument / pow2z q11EdgeS004G015082F03LogK) = q11EdgeS004G015082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G015082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G015082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F03LogArgument = N3.frac (970114104331081186362149364529471195401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966562025555895182313652053120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (970114104331081186362149364529471195401 : Int) * 1 * (966562025555895182313652053120800000000 : Int) = (970114104331081186362149364529471195401 : Int) * 30205063298621724447301626660025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F03LogArgument / pow2z q11EdgeS004G015082F03LogK) = N3.frac (970114104331081186362149364529471195401) (966562025555895182313652053120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (966562025555895182313652053120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1103552291296 : Int)-1) * 966562025555895182313652053120800000000 < (970114104331081186362149364529471195401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578892309973577047002974956422075058175 rfl
  have hInt18 : (970114104331081186362149364529471195401 : Int) * 1099511627776 ≤ (1103552291296 : Int) * 966562025555895182313652053120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387669715582318135310677096698724941824 rfl
  have hBridge19 : (rup (q11EdgeS004G015082F03LogArgument / pow2z q11EdgeS004G015082F03LogK)) = N3.frac (1103552291296) 1099511627776 := root129_rup_cert (1103552291296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082F03LogUp = N3.frac (34486009103) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1103552291296 : Int) * 34359738368 = (34486009103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082F03LogArgument / pow2z q11EdgeS004G015082F03LogK)) = q11EdgeS004G015082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082F03LogY_exact : logCoordinate q11EdgeS004G015082F03LogDown = q11EdgeS004G015082F03LogY := by
  have hBridge1 : q11EdgeS004G015082F03LogDown = N3.frac (1103552291295) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1103552291295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (4040663519 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082F03LogDown - (1 : Rat)) = N3.frac (4040663519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1103552291295 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2203063919071 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082F03LogDown + (1 : Rat)) = N3.frac (2203063919071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4040663519 : Int) * 1099511627776 * (2203063919071 : Int) = (4040663519 : Int) * 1099511627776 * (2203063919071 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082F03LogDown - (1 : Rat)) / (q11EdgeS004G015082F03LogDown + (1 : Rat))) = N3.frac (4040663519) (2203063919071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082F03LogDown = ((q11EdgeS004G015082F03LogDown - (1 : Rat)) / (q11EdgeS004G015082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082F03LogDown = N3.frac (4040663519) (2203063919071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt23 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4040663519 : Int) * 2203063919071 = (4040663519 : Int) * 2203063919071 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082F03LogDown = q11EdgeS004G015082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082F03LogH0 : Rat := ((9331999443764024141909867648471766999703377893689719699706739733561689621497364696481864519973586143773898097237098327346667628 : Rat) / 9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465)
def q11EdgeS004G015082F03LogH1 : Rat := ((640913830451658973528835914717467289856759237248525478775311552927237001814745098049062950236825325283 : Rat) / 1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865)
def q11EdgeS004G015082F03LogH2 : Rat := ((79231315213668621671215937224977473879426018927768647389898895579217663070048 : Rat) / 396155624171022951585004690896534600358987692328416087011995392763875228296265)
def q11EdgeS004G015082F03LogH3 : Rat := ((2332086861416724960446236597311843431271411653470319 : Rat) / 16324565317954289659337124678118264807742905983642933)
def q11EdgeS004G015082F03LogH4 : Rat := ((53388543889292274009703700 : Rat) / 480495572519734890112801059)
def q11EdgeS004G015082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082F03LogP1 : Rat := ((16326961673777463361 : Rat) / 4853490631512473637503041)
def q11EdgeS004G015082F03LogP2 : Rat := ((266569677496998187924021975183697416321 : Rat) / 23556371310179350157773628684153340270913284247681)
def q11EdgeS004G015082F03LogP3 : Rat := ((4352272907884708144193460503428304588166267650732940914881 : Rat) / 114330627466384690212122565915305800969404817410798293509955380307034697921)
def q11EdgeS004G015082F03LogP4 : Rat := ((71059392960853622095990875731001934551576822992623943950400048713010797175041 : Rat) / 554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761)
def q11EdgeS004G015082F03LogP5 : Rat := ((1160183985433749151806433953481547374183607326649647239233829298027413901079052178004589681172801 : Rat) / 2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201)
def q11EdgeS004G015082F03LogP6 : Rat := ((18942279464707213222933603531693418253927827960104293957222252445997185257169762135119150775605430184006597287244161 : Rat) / 13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241)
theorem q11EdgeS004G015082F03LogH6_exact : hsum (q11EdgeS004G015082F03LogY ^ 2) 6 0 = q11EdgeS004G015082F03LogH6 := by
  have hBridge1 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt2 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge6 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge8 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082F03LogH5_exact : hsum (q11EdgeS004G015082F03LogY ^ 2) 5 1 = q11EdgeS004G015082F03LogH5 := by
  have hBridge1 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt2 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge6 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge8 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16326961673777463361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4853490631512473637503041 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH6)) = q11EdgeS004G015082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 5 0 q11EdgeS004G015082F03LogH6 q11EdgeS004G015082F03LogH5 q11EdgeS004G015082F03LogH6_exact hBridge32
theorem q11EdgeS004G015082F03LogH4_exact : hsum (q11EdgeS004G015082F03LogY ^ 2) 4 2 = q11EdgeS004G015082F03LogH4 := by
  have hBridge1 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt2 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge6 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge8 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F03LogH4 = N3.frac (53388543889292274009703700) (480495572519734890112801059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53388396946637210012533451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16326961673777463361 : Int) * (1 : Int) * (53388396946637210012533451 : Int) = (16326961673777463361 : Int) * 4853490631512473637503041 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH5) = N3.frac (16326961673777463361) (53388396946637210012533451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53388396946637210012533451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480495572519734890112801059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53388396946637210012533451 + (16326961673777463361 : Int) * 9) * (480495572519734890112801059 : Int) = (53388543889292274009703700 : Int) * 9 * 53388396946637210012533451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH5)) = N3.frac (53388543889292274009703700) (480495572519734890112801059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480495572519734890112801059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480495572519734890112801059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53388543889292274009703700 : Int) * 480495572519734890112801059 = (53388543889292274009703700 : Int) * 480495572519734890112801059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH5)) = q11EdgeS004G015082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 4 1 q11EdgeS004G015082F03LogH5 q11EdgeS004G015082F03LogH4 q11EdgeS004G015082F03LogH5_exact hBridge32
theorem q11EdgeS004G015082F03LogH3_exact : hsum (q11EdgeS004G015082F03LogY ^ 2) 3 3 = q11EdgeS004G015082F03LogH3 := by
  have hBridge1 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt2 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge6 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge8 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F03LogH3 = N3.frac (2332086861416724960446236597311843431271411653470319) (16324565317954289659337124678118264807742905983642933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F03LogH4 = N3.frac (53388543889292274009703700) (480495572519734890112801059) := rfl
  have hInt19 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480495572519734890112801059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2332080759707755665619589239731180686820415140520419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16326961673777463361 : Int) * (53388543889292274009703700 : Int) * (2332080759707755665619589239731180686820415140520419 : Int) = (871672709899260949622511523249207285216135700 : Int) * 4853490631512473637503041 * 480495572519734890112801059 := rfl
  have hBridge23 : ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH4) = N3.frac (871672709899260949622511523249207285216135700) (2332080759707755665619589239731180686820415140520419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2332080759707755665619589239731180686820415140520419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16324565317954289659337124678118264807742905983642933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2332080759707755665619589239731180686820415140520419 + (871672709899260949622511523249207285216135700 : Int) * 7) * (16324565317954289659337124678118264807742905983642933 : Int) = (2332086861416724960446236597311843431271411653470319 : Int) * 7 * 2332080759707755665619589239731180686820415140520419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH4)) = N3.frac (2332086861416724960446236597311843431271411653470319) (16324565317954289659337124678118264807742905983642933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16324565317954289659337124678118264807742905983642933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16324565317954289659337124678118264807742905983642933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2332086861416724960446236597311843431271411653470319 : Int) * 16324565317954289659337124678118264807742905983642933 = (2332086861416724960446236597311843431271411653470319 : Int) * 16324565317954289659337124678118264807742905983642933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH4)) = q11EdgeS004G015082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 3 2 q11EdgeS004G015082F03LogH4 q11EdgeS004G015082F03LogH3 q11EdgeS004G015082F03LogH4_exact hBridge32
theorem q11EdgeS004G015082F03LogH2_exact : hsum (q11EdgeS004G015082F03LogY ^ 2) 2 4 = q11EdgeS004G015082F03LogH2 := by
  have hBridge1 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt2 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge6 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge8 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F03LogH2 = N3.frac (79231315213668621671215937224977473879426018927768647389898895579217663070048) (396155624171022951585004690896534600358987692328416087011995392763875228296265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F03LogH3 = N3.frac (2332086861416724960446236597311843431271411653470319) (16324565317954289659337124678118264807742905983642933) := rfl
  have hInt19 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16324565317954289659337124678118264807742905983642933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79231124834204590317000938179306920071797538465683217402399078552775045659253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16326961673777463361 : Int) * (2332086861416724960446236597311843431271411653470319 : Int) * (79231124834204590317000938179306920071797538465683217402399078552775045659253 : Int) = (38075892806270842999809134110761525696092417085997499963405288523482159 : Int) * 4853490631512473637503041 * 16324565317954289659337124678118264807742905983642933 := rfl
  have hBridge23 : ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH3) = N3.frac (38075892806270842999809134110761525696092417085997499963405288523482159) (79231124834204590317000938179306920071797538465683217402399078552775045659253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79231124834204590317000938179306920071797538465683217402399078552775045659253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396155624171022951585004690896534600358987692328416087011995392763875228296265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79231124834204590317000938179306920071797538465683217402399078552775045659253 + (38075892806270842999809134110761525696092417085997499963405288523482159 : Int) * 5) * (396155624171022951585004690896534600358987692328416087011995392763875228296265 : Int) = (79231315213668621671215937224977473879426018927768647389898895579217663070048 : Int) * 5 * 79231124834204590317000938179306920071797538465683217402399078552775045659253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH3)) = N3.frac (79231315213668621671215937224977473879426018927768647389898895579217663070048) (396155624171022951585004690896534600358987692328416087011995392763875228296265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396155624171022951585004690896534600358987692328416087011995392763875228296265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396155624171022951585004690896534600358987692328416087011995392763875228296265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79231315213668621671215937224977473879426018927768647389898895579217663070048 : Int) * 396155624171022951585004690896534600358987692328416087011995392763875228296265 = (79231315213668621671215937224977473879426018927768647389898895579217663070048 : Int) * 396155624171022951585004690896534600358987692328416087011995392763875228296265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH3)) = q11EdgeS004G015082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 2 3 q11EdgeS004G015082F03LogH3 q11EdgeS004G015082F03LogH2 q11EdgeS004G015082F03LogH3_exact hBridge32
theorem q11EdgeS004G015082F03LogH1_exact : hsum (q11EdgeS004G015082F03LogY ^ 2) 1 5 = q11EdgeS004G015082F03LogH1 := by
  have hBridge1 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt2 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge6 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge8 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F03LogH1 = N3.frac (640913830451658973528835914717467289856759237248525478775311552927237001814745098049062950236825325283) (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F03LogH2 = N3.frac (79231315213668621671215937224977473879426018927768647389898895579217663070048) (396155624171022951585004690896534600358987692328416087011995392763875228296265) := rfl
  have hInt19 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396155624171022951585004690896534600358987692328416087011995392763875228296265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16326961673777463361 : Int) * (79231315213668621671215937224977473879426018927768647389898895579217663070048 : Int) * (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 : Int) = (1293606646856548836371149054123722173829443234264239522772363384297090593076507816351309096511328 : Int) * 4853490631512473637503041 * 396155624171022951585004690896534600358987692328416087011995392763875228296265 := rfl
  have hBridge23 : ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH2) = N3.frac (1293606646856548836371149054123722173829443234264239522772363384297090593076507816351309096511328) (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 + (1293606646856548836371149054123722173829443234264239522772363384297090593076507816351309096511328 : Int) * 3) * (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 : Int) = (640913830451658973528835914717467289856759237248525478775311552927237001814745098049062950236825325283 : Int) * 3 * 1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH2)) = N3.frac (640913830451658973528835914717467289856759237248525478775311552927237001814745098049062950236825325283) (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (640913830451658973528835914717467289856759237248525478775311552927237001814745098049062950236825325283 : Int) * 1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 = (640913830451658973528835914717467289856759237248525478775311552927237001814745098049062950236825325283 : Int) * 1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH2)) = q11EdgeS004G015082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 1 4 q11EdgeS004G015082F03LogH2 q11EdgeS004G015082F03LogH1 q11EdgeS004G015082F03LogH2_exact hBridge32
theorem q11EdgeS004G015082F03LogH0_exact : hsum (q11EdgeS004G015082F03LogY ^ 2) 0 6 = q11EdgeS004G015082F03LogH0 := by
  have hBridge1 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt2 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge6 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge8 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082F03LogH0 = N3.frac (9331999443764024141909867648471766999703377893689719699706739733561689621497364696481864519973586143773898097237098327346667628) (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082F03LogH1 = N3.frac (640913830451658973528835914717467289856759237248525478775311552927237001814745098049062950236825325283) (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865) := rfl
  have hInt19 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16326961673777463361 : Int) * (640913830451658973528835914717467289856759237248525478775311552927237001814745098049062950236825325283 : Int) * (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 : Int) = (10464175545978143360806156473483523865796241211124986712887521714299897370177713729986132685368452383282996841823439456163 : Int) * 4853490631512473637503041 * 1922737610535036350939998630705239498403756223415873643607366341691558114172456064623739796783186441865 := rfl
  have hBridge23 : ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH1) = N3.frac (10464175545978143360806156473483523865796241211124986712887521714299897370177713729986132685368452383282996841823439456163) (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 + (10464175545978143360806156473483523865796241211124986712887521714299897370177713729986132685368452383282996841823439456163 : Int) * 1) * (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 : Int) = (9331999443764024141909867648471766999703377893689719699706739733561689621497364696481864519973586143773898097237098327346667628 : Int) * 1 * 9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH1)) = N3.frac (9331999443764024141909867648471766999703377893689719699706739733561689621497364696481864519973586143773898097237098327346667628) (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9331999443764024141909867648471766999703377893689719699706739733561689621497364696481864519973586143773898097237098327346667628 : Int) * 9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 = (9331999443764024141909867648471766999703377893689719699706739733561689621497364696481864519973586143773898097237098327346667628 : Int) * 9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082F03LogY ^ 2) * q11EdgeS004G015082F03LogH1)) = q11EdgeS004G015082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 0 5 q11EdgeS004G015082F03LogH1 q11EdgeS004G015082F03LogH0 q11EdgeS004G015082F03LogH1_exact hBridge32
theorem q11EdgeS004G015082F03LogP0_exact : (q11EdgeS004G015082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082F03LogP0 := by
  have hBridge1 : q11EdgeS004G015082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082F03LogP1_exact : (q11EdgeS004G015082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082F03LogP1 := by
  have hBridge1 : q11EdgeS004G015082F03LogP1 = N3.frac (16326961673777463361) (4853490631512473637503041) := rfl
  have hBridge2 : q11EdgeS004G015082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt4 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge8 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge10 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16326961673777463361 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 1 * 4853490631512473637503041 := rfl
  have hBridge15 : (q11EdgeS004G015082F03LogP0 * (q11EdgeS004G015082F03LogY ^ 2)) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16326961673777463361 : Int) * 4853490631512473637503041 = (16326961673777463361 : Int) * 4853490631512473637503041 := rfl
  have hBridge19 : (q11EdgeS004G015082F03LogP0 * (q11EdgeS004G015082F03LogY ^ 2)) = q11EdgeS004G015082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 0 q11EdgeS004G015082F03LogP0 q11EdgeS004G015082F03LogP1 q11EdgeS004G015082F03LogP0_exact hBridge19
theorem q11EdgeS004G015082F03LogP2_exact : (q11EdgeS004G015082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082F03LogP2 := by
  have hBridge1 : q11EdgeS004G015082F03LogP2 = N3.frac (266569677496998187924021975183697416321) (23556371310179350157773628684153340270913284247681) := rfl
  have hBridge2 : q11EdgeS004G015082F03LogP1 = N3.frac (16326961673777463361) (4853490631512473637503041) := rfl
  have hBridge3 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt4 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge8 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge10 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge9.trans hBridge8
  have hInt11 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23556371310179350157773628684153340270913284247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16326961673777463361 : Int) * (16326961673777463361 : Int) * (23556371310179350157773628684153340270913284247681 : Int) = (266569677496998187924021975183697416321 : Int) * 4853490631512473637503041 * 4853490631512473637503041 := rfl
  have hBridge15 : (q11EdgeS004G015082F03LogP1 * (q11EdgeS004G015082F03LogY ^ 2)) = N3.frac (266569677496998187924021975183697416321) (23556371310179350157773628684153340270913284247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23556371310179350157773628684153340270913284247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23556371310179350157773628684153340270913284247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (266569677496998187924021975183697416321 : Int) * 23556371310179350157773628684153340270913284247681 = (266569677496998187924021975183697416321 : Int) * 23556371310179350157773628684153340270913284247681 := rfl
  have hBridge19 : (q11EdgeS004G015082F03LogP1 * (q11EdgeS004G015082F03LogY ^ 2)) = q11EdgeS004G015082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 1 q11EdgeS004G015082F03LogP1 q11EdgeS004G015082F03LogP2 q11EdgeS004G015082F03LogP1_exact hBridge19
theorem q11EdgeS004G015082F03LogP3_exact : (q11EdgeS004G015082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082F03LogP3 := by
  have hBridge1 : q11EdgeS004G015082F03LogP3 = N3.frac (4352272907884708144193460503428304588166267650732940914881) (114330627466384690212122565915305800969404817410798293509955380307034697921) := rfl
  have hBridge2 : q11EdgeS004G015082F03LogP2 = N3.frac (266569677496998187924021975183697416321) (23556371310179350157773628684153340270913284247681) := rfl
  have hBridge3 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt4 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge8 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge10 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge9.trans hBridge8
  have hInt11 : (23556371310179350157773628684153340270913284247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (114330627466384690212122565915305800969404817410798293509955380307034697921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (266569677496998187924021975183697416321 : Int) * (16326961673777463361 : Int) * (114330627466384690212122565915305800969404817410798293509955380307034697921 : Int) = (4352272907884708144193460503428304588166267650732940914881 : Int) * 23556371310179350157773628684153340270913284247681 * 4853490631512473637503041 := rfl
  have hBridge15 : (q11EdgeS004G015082F03LogP2 * (q11EdgeS004G015082F03LogY ^ 2)) = N3.frac (4352272907884708144193460503428304588166267650732940914881) (114330627466384690212122565915305800969404817410798293509955380307034697921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (114330627466384690212122565915305800969404817410798293509955380307034697921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (114330627466384690212122565915305800969404817410798293509955380307034697921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4352272907884708144193460503428304588166267650732940914881 : Int) * 114330627466384690212122565915305800969404817410798293509955380307034697921 = (4352272907884708144193460503428304588166267650732940914881 : Int) * 114330627466384690212122565915305800969404817410798293509955380307034697921 := rfl
  have hBridge19 : (q11EdgeS004G015082F03LogP2 * (q11EdgeS004G015082F03LogY ^ 2)) = q11EdgeS004G015082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 2 q11EdgeS004G015082F03LogP2 q11EdgeS004G015082F03LogP3 q11EdgeS004G015082F03LogP2_exact hBridge19
theorem q11EdgeS004G015082F03LogP4_exact : (q11EdgeS004G015082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082F03LogP4 := by
  have hBridge1 : q11EdgeS004G015082F03LogP4 = N3.frac (71059392960853622095990875731001934551576822992623943950400048713010797175041) (554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761) := rfl
  have hBridge2 : q11EdgeS004G015082F03LogP3 = N3.frac (4352272907884708144193460503428304588166267650732940914881) (114330627466384690212122565915305800969404817410798293509955380307034697921) := rfl
  have hBridge3 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt4 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge8 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge10 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge9.trans hBridge8
  have hInt11 : (114330627466384690212122565915305800969404817410798293509955380307034697921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4352272907884708144193460503428304588166267650732940914881 : Int) * (16326961673777463361 : Int) * (554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761 : Int) = (71059392960853622095990875731001934551576822992623943950400048713010797175041 : Int) * 114330627466384690212122565915305800969404817410798293509955380307034697921 * 4853490631512473637503041 := rfl
  have hBridge15 : (q11EdgeS004G015082F03LogP3 * (q11EdgeS004G015082F03LogY ^ 2)) = N3.frac (71059392960853622095990875731001934551576822992623943950400048713010797175041) (554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71059392960853622095990875731001934551576822992623943950400048713010797175041 : Int) * 554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761 = (71059392960853622095990875731001934551576822992623943950400048713010797175041 : Int) * 554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761 := rfl
  have hBridge19 : (q11EdgeS004G015082F03LogP3 * (q11EdgeS004G015082F03LogY ^ 2)) = q11EdgeS004G015082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 3 q11EdgeS004G015082F03LogP3 q11EdgeS004G015082F03LogP4 q11EdgeS004G015082F03LogP3_exact hBridge19
theorem q11EdgeS004G015082F03LogP5_exact : (q11EdgeS004G015082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082F03LogP5 := by
  have hBridge1 : q11EdgeS004G015082F03LogP5 = N3.frac (1160183985433749151806433953481547374183607326649647239233829298027413901079052178004589681172801) (2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201) := rfl
  have hBridge2 : q11EdgeS004G015082F03LogP4 = N3.frac (71059392960853622095990875731001934551576822992623943950400048713010797175041) (554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761) := rfl
  have hBridge3 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt4 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge8 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge10 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge9.trans hBridge8
  have hInt11 : (554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71059392960853622095990875731001934551576822992623943950400048713010797175041 : Int) * (16326961673777463361 : Int) * (2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201 : Int) = (1160183985433749151806433953481547374183607326649647239233829298027413901079052178004589681172801 : Int) * 554902629303040793922077526899059018298342344420165553710639636851820523570694390944802250153877761 * 4853490631512473637503041 := rfl
  have hBridge15 : (q11EdgeS004G015082F03LogP4 * (q11EdgeS004G015082F03LogY ^ 2)) = N3.frac (1160183985433749151806433953481547374183607326649647239233829298027413901079052178004589681172801) (2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1160183985433749151806433953481547374183607326649647239233829298027413901079052178004589681172801 : Int) * 2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201 = (1160183985433749151806433953481547374183607326649647239233829298027413901079052178004589681172801 : Int) * 2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201 := rfl
  have hBridge19 : (q11EdgeS004G015082F03LogP4 * (q11EdgeS004G015082F03LogY ^ 2)) = q11EdgeS004G015082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 4 q11EdgeS004G015082F03LogP4 q11EdgeS004G015082F03LogP5 q11EdgeS004G015082F03LogP4_exact hBridge19
theorem q11EdgeS004G015082F03LogP6_exact : (q11EdgeS004G015082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082F03LogP6 := by
  have hBridge1 : q11EdgeS004G015082F03LogP6 = N3.frac (18942279464707213222933603531693418253927827960104293957222252445997185257169762135119150775605430184006597287244161) (13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241) := rfl
  have hBridge2 : q11EdgeS004G015082F03LogP5 = N3.frac (1160183985433749151806433953481547374183607326649647239233829298027413901079052178004589681172801) (2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201) := rfl
  have hBridge3 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hInt4 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge8 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge10 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge9.trans hBridge8
  have hInt11 : (2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1160183985433749151806433953481547374183607326649647239233829298027413901079052178004589681172801 : Int) * (16326961673777463361 : Int) * (13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241 : Int) = (18942279464707213222933603531693418253927827960104293957222252445997185257169762135119150775605430184006597287244161 : Int) * 2693214712723947522010535885228078936848344039667679242343442091209228087041845459961943588410072373830163005552743579771201 * 4853490631512473637503041 := rfl
  have hBridge15 : (q11EdgeS004G015082F03LogP5 * (q11EdgeS004G015082F03LogY ^ 2)) = N3.frac (18942279464707213222933603531693418253927827960104293957222252445997185257169762135119150775605430184006597287244161) (13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18942279464707213222933603531693418253927827960104293957222252445997185257169762135119150775605430184006597287244161 : Int) * 13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241 = (18942279464707213222933603531693418253927827960104293957222252445997185257169762135119150775605430184006597287244161 : Int) * 13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241 := rfl
  have hBridge19 : (q11EdgeS004G015082F03LogP5 * (q11EdgeS004G015082F03LogY ^ 2)) = q11EdgeS004G015082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03LogY ^ 2) 5 q11EdgeS004G015082F03LogP5 q11EdgeS004G015082F03LogP6 q11EdgeS004G015082F03LogP5_exact hBridge19
def q11EdgeS004G015082F03LogPositive : QI := ⟨((3814650180945 : Rat) / 1099511627776), ((3814650180947 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082F03LogPositive_exact : logPos q11EdgeS004G015082F03LogArgument q11EdgeS004G015082F03LogK = q11EdgeS004G015082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082F03LogArgument q11EdgeS004G015082F03LogK q11EdgeS004G015082F03LogDown q11EdgeS004G015082F03LogUp q11EdgeS004G015082F03LogY q11EdgeS004G015082F03LogH0 q11EdgeS004G015082F03LogP6 q11EdgeS004G015082F03LogPositive
    q11EdgeS004G015082F03LogDown_exact q11EdgeS004G015082F03LogUp_exact q11EdgeS004G015082F03LogY_exact q11EdgeS004G015082F03LogH0_exact q11EdgeS004G015082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F03LogDown = N3.frac (1103552291295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082F03LogUp = N3.frac (34486009103) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G015082F03LogY = N3.frac (4040663519) (2203063919071) := rfl
  have hBridge7 : q11EdgeS004G015082F03LogH0 = N3.frac (9331999443764024141909867648471766999703377893689719699706739733561689621497364696481864519973586143773898097237098327346667628) (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465) := rfl
  have hBridge8 : q11EdgeS004G015082F03LogP6 = N3.frac (18942279464707213222933603531693418253927827960104293957222252445997185257169762135119150775605430184006597287244161) (13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1103552291295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1103552291294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2203063919071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2203063919070 rfl
  have hInt15 : (0 : Int) * 2203063919071 ≤ (4040663519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4040663519 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G015082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4040663519 : Int) * (9331999443764024141909867648471766999703377893689719699706739733561689621497364696481864519973586143773898097237098327346667628 : Int) * (20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015 : Int) = (37707469711745584394850481193298185017169522876103110695940658239830499189585319683712777610957716374751079025929457904725599950677862932 : Int) * 2203063919071 * 9331988979588478163766506842315293516179512097448508574720026846039975321599994518768134533840900775321514814240256503907211465 := rfl
  have hBridge21 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogH0) = N3.frac (37707469711745584394850481193298185017169522876103110695940658239830499189585319683712777610957716374751079025929457904725599950677862932) (20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (37707469711745584394850481193298185017169522876103110695940658239830499189585319683712777610957716374751079025929457904725599950677862932 : Int) * (20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015 : Int) = (75414939423491168789700962386596370034339045752206221391881316479660998379170639367425555221915432749502158051858915809451199901355725864 : Int) * 1 * 20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogH0)) = N3.frac (75414939423491168789700962386596370034339045752206221391881316479660998379170639367425555221915432749502158051858915809451199901355725864) (20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (28797333223865806129697413854011309559211852059174645556547826929697754874096861356434147077097504470192966802168225476660040337058745300969608747477907164758111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4040663519 : Int) * (18942279464707213222933603531693418253927827960104293957222252445997185257169762135119150775605430184006597287244161 : Int) * (28797333223865806129697413854011309559211852059174645556547826929697754874096861356434147077097504470192966802168225476660040337058745300969608747477907164758111 : Int) = (76539377599745284486062225949723155431054852897301608028200102033549344045330491049283501257249416882816914913891845398462559 : Int) * 2203063919071 * 13071492376857237327820151188149016580963428633922555800133970360706653186528215743608047243091058546782682634160400413527289903247835687439721722241 := rfl
  have hBridge31 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) = N3.frac (76539377599745284486062225949723155431054852897301608028200102033549344045330491049283501257249416882816914913891845398462559) (28797333223865806129697413854011309559211852059174645556547826929697754874096861356434147077097504470192966802168225476660040337058745300969608747477907164758111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2203063919071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4040663519 : Int) * (4040663519 : Int) * (4853490631512473637503041 : Int) = (16326961673777463361 : Int) * 2203063919071 * 2203063919071 := rfl
  have hBridge36 : (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) = N3.frac (16326961673777463361) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G015082F03LogY ^ 2) = (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogY) := pow_two q11EdgeS004G015082F03LogY
  have hBridge38 : (q11EdgeS004G015082F03LogY ^ 2) = N3.frac (16326961673777463361) (4853490631512473637503041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4853490631512473637503041 - (16326961673777463361 : Int) * 1) * (4853490631512473637503041 : Int) = (4853474304550799860039680 : Int) * 1 * 4853490631512473637503041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2)) = N3.frac (4853474304550799860039680) (4853490631512473637503041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (28797333223865806129697413854011309559211852059174645556547826929697754874096861356434147077097504470192966802168225476660040337058745300969608747477907164758111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4853490631512473637503041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (28797236350709649127428269326893153449691505811743512342430478232812824001497068500891168557360304686861452218147344258863299334907304826647442629385201679073280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4853474304550799860039680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (76539377599745284486062225949723155431054852897301608028200102033549344045330491049283501257249416882816914913891845398462559 : Int) * 4853490631512473637503041 * (28797236350709649127428269326893153449691505811743512342430478232812824001497068500891168557360304686861452218147344258863299334907304826647442629385201679073280 : Int) = (76539377599745284486062225949723155431054852897301608028200102033549344045330491049283501257249416882816914913891845398462559 : Int) * 28797333223865806129697413854011309559211852059174645556547826929697754874096861356434147077097504470192966802168225476660040337058745300969608747477907164758111 * (4853474304550799860039680 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) / ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2))) = N3.frac (76539377599745284486062225949723155431054852897301608028200102033549344045330491049283501257249416882816914913891845398462559) (28797236350709649127428269326893153449691505811743512342430478232812824001497068500891168557360304686861452218147344258863299334907304826647442629385201679073280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28797236350709649127428269326893153449691505811743512342430478232812824001497068500891168557360304686861452218147344258863299334907304826647442629385201679073280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14398618175354824563714134663446576724845752905871756171215239116406412000748534250445584278680152343430726109073672129431649667453652413323721314692600839536640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (76539377599745284486062225949723155431054852897301608028200102033549344045330491049283501257249416882816914913891845398462559 : Int) * (14398618175354824563714134663446576724845752905871756171215239116406412000748534250445584278680152343430726109073672129431649667453652413323721314692600839536640 : Int) = (76539377599745284486062225949723155431054852897301608028200102033549344045330491049283501257249416882816914913891845398462559 : Int) * 1 * 28797236350709649127428269326893153449691505811743512342430478232812824001497068500891168557360304686861452218147344258863299334907304826647442629385201679073280 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) / ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2)))) = N3.frac (76539377599745284486062225949723155431054852897301608028200102033549344045330491049283501257249416882816914913891845398462559) (14398618175354824563714134663446576724845752905871756171215239116406412000748534250445584278680152343430726109073672129431649667453652413323721314692600839536640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G015082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G015082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G015082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G015082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((34486009103 : Int) * 1099511627776 - (1103552291295 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G015082F03LogUp - q11EdgeS004G015082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1103552291295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1103552291295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1103552291295 : Int) = (1 : Int) * 1099511627776 * (1103552291295 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G015082F03LogUp - q11EdgeS004G015082F03LogDown) / q11EdgeS004G015082F03LogDown) = N3.frac (1) (1103552291295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (14398618175354824563714134663446576724845752905871756171215239116406412000748534250445584278680152343430726109073672129431649667453652413323721314692600839536640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((75414939423491168789700962386596370034339045752206221391881316479660998379170639367425555221915432749502158051858915809451199901355725864 : Int) * 14398618175354824563714134663446576724845752905871756171215239116406412000748534250445584278680152343430726109073672129431649667453652413323721314692600839536640 - (76539377599745284486062225949723155431054852897301608028200102033549344045330491049283501257249416882816914913891845398462559 : Int) * 20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015) * (221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256 : Int) = (813387712602598888380222849031873899256513934725142319953370237643297853716894644652283277713703229690105097952026186391042345608519159299532481363748361992777 : Int) * 20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015 * 14398618175354824563714134663446576724845752905871756171215239116406412000748534250445584278680152343430726109073672129431649667453652413323721314692600839536640 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) / ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2))))) = N3.frac (813387712602598888380222849031873899256513934725142319953370237643297853716894644652283277713703229690105097952026186391042345608519159299532481363748361992777) (221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G015082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((813387712602598888380222849031873899256513934725142319953370237643297853716894644652283277713703229690105097952026186391042345608519159299532481363748361992777 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256) * (21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000 : Int) = (73366282492875473473721521445131464517543083152785306073524207281086485002850260503812070302504240009822446841000454033049618154678847215783757034738891756949196668316972215801 : Int) * 221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) / ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2))))) + ((q11EdgeS004G015082F03LogK : Rat) * L2.lo)) = N3.frac (73366282492875473473721521445131464517543083152785306073524207281086485002850260503812070302504240009822446841000454033049618154678847215783757034738891756949196668316972215801) (21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (14398618175354824563714134663446576724845752905871756171215239116406412000748534250445584278680152343430726109073672129431649667453652413323721314692600839536640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1108693599502321491405988369085386407813122973752125225183573411963293724057637137284309989458371730444165910398672753966237024393931235825926541231330264644321280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((75414939423491168789700962386596370034339045752206221391881316479660998379170639367425555221915432749502158051858915809451199901355725864 : Int) * 14398618175354824563714134663446576724845752905871756171215239116406412000748534250445584278680152343430726109073672129431649667453652413323721314692600839536640 + (76539377599745284486062225949723155431054852897301608028200102033549344045330491049283501257249416882816914913891845398462559 : Int) * 20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015) * (1108693599502321491405988369085386407813122973752125225183573411963293724057637137284309989458371730444165910398672753966237024393931235825926541231330264644321280 : Int) = (4066938563012994441901114245159381283346720034399522453349647445582425651031819407709052731384229315049508470655752521614405344452795750302559146162933173197971 : Int) * 20558968214099574928264146314598867553194111668561566560246650780027159568736207522729445129275310536472658866724524052874118314222043349015 * 14398618175354824563714134663446576724845752905871756171215239116406412000748534250445584278680152343430726109073672129431649667453652413323721314692600839536640 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) / ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2))))) = N3.frac (4066938563012994441901114245159381283346720034399522453349647445582425651031819407709052731384229315049508470655752521614405344452795750302559146162933173197971) (1108693599502321491405988369085386407813122973752125225183573411963293724057637137284309989458371730444165910398672753966237024393931235825926541231330264644321280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1108693599502321491405988369085386407813122973752125225183573411963293724057637137284309989458371730444165910398672753966237024393931235825926541231330264644321280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1103552291295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4066938563012994441901114245159381283346720034399522453349647445582425651031819407709052731384229315049508470655752521614405344452795750302559146162933173197971 : Int) * 1103552291295 + (1 : Int) * 1108693599502321491405988369085386407813122973752125225183573411963293724057637137284309989458371730444165910398672753966237024393931235825926541231330264644321280) * (221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256 : Int) = (813387712803530662660042113952101945064576293599003939459248986477635033950362835558795805765425318410210773590749944037290321181710141339543757532820564739511 : Int) * 1108693599502321491405988369085386407813122973752125225183573411963293724057637137284309989458371730444165910398672753966237024393931235825926541231330264644321280 * 1103552291295 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) / ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2))))) + ((q11EdgeS004G015082F03LogUp - q11EdgeS004G015082F03LogDown) / q11EdgeS004G015082F03LogDown)) = N3.frac (813387712803530662660042113952101945064576293599003939459248986477635033950362835558795805765425318410210773590749944037290321181710141339543757532820564739511) (221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G015082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((813387712803530662660042113952101945064576293599003939459248986477635033950362835558795805765425318410210773590749944037290321181710141339543757532820564739511 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256) * (21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000 : Int) = (73366282492894635821075314862530160419148121865092210678180331560355366076364916723568178229074117560520194611795999180763318819768632194269460340990704066078211688804884419079 : Int) * 221738719900464298281197673817077281562624594750425045036714682392658744811527427456861997891674346088833182079734550793247404878786247165185308246266052928864256 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) / ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2))))) + ((q11EdgeS004G015082F03LogUp - q11EdgeS004G015082F03LogDown) / q11EdgeS004G015082F03LogDown)) + ((q11EdgeS004G015082F03LogK : Rat) * L2.hi)) = N3.frac (73366282492894635821075314862530160419148121865092210678180331560355366076364916723568178229074117560520194611795999180763318819768632194269460340990704066078211688804884419079) (21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3814650180945 : Int) * 21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000 ≤ (73366282492875473473721521445131464517543083152785306073524207281086485002850260503812070302504240009822446841000454033049618154678847215783757034738891756949196668316972215801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14387178812053405783317766183970171782490074039296027299109698668588579445785188799418842503898959719944887872084792709200525344865267485328498453898954724750087323123057688576 rfl
  have hInt114 : (73366282492875473473721521445131464517543083152785306073524207281086485002850260503812070302504240009822446841000454033049618154678847215783757034738891756949196668316972215801 : Int) * 1099511627776 < ((3814650180945 : Int)+1) * 21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6759473400133817487212712657532712277666232680524476416092125747825561714371769538065707771109656354505908453573485831720438407765562055418696622687392180849912676876942311423 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) / ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2))))) + ((q11EdgeS004G015082F03LogK : Rat) * L2.lo))) = N3.frac (3814650180945) 1099511627776 := root129_rdn_cert (3814650180945 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3814650180947 : Int)-1) * 21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000 < (73366282492894635821075314862530160419148121865092210678180331560355366076364916723568178229074117560520194611795999180763318819768632194269460340990704066078211688804884419079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14309750330844709045261217695843333334393413268880478610190114574432419862709226523116638205570959689979291398415897257962860476883219745696492737789217787368423681091440738303 rfl
  have hInt118 : (73366282492894635821075314862530160419148121865092210678180331560355366076364916723568178229074117560520194611795999180763318819768632194269460340990704066078211688804884419079 : Int) * 1099511627776 ≤ (3814650180947 : Int) * 21146652212187223270530478841502884060156306719820503715201824416414141160156958337484550275008616074450796325658278540920963752630829540747195076586346905600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6836901881342514225269261145659550725762893450940025105011709841981721297447731814367912069437656384471504927242381282958103275747609795050702338797129118231576318908559261696 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) / ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2))))) + ((q11EdgeS004G015082F03LogUp - q11EdgeS004G015082F03LogDown) / q11EdgeS004G015082F03LogDown)) + ((q11EdgeS004G015082F03LogK : Rat) * L2.hi))) = N3.frac (3814650180947) 1099511627776 := root129_rup_cert (3814650180947 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G015082F03LogPositive.lo = N3.frac (3814650180945) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G015082F03LogPositive.hi = N3.frac (3814650180947) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3814650180945 : Int) * 1099511627776 = (3814650180945 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) / ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2))))) + ((q11EdgeS004G015082F03LogK : Rat) * L2.lo))) = q11EdgeS004G015082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3814650180947 : Int) * 1099511627776 = (3814650180947 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082F03LogY * q11EdgeS004G015082F03LogP6) / ((1 : Rat) - (q11EdgeS004G015082F03LogY ^ 2))))) + ((q11EdgeS004G015082F03LogUp - q11EdgeS004G015082F03LogDown) / q11EdgeS004G015082F03LogDown)) + ((q11EdgeS004G015082F03LogK : Rat) * L2.hi))) = q11EdgeS004G015082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G015082F03LogValue : QI := ⟨((3814650180945 : Rat) / 1099511627776), ((3814650180947 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082F03LogValue_exact : logI q11EdgeS004G015082F03LogArgument = q11EdgeS004G015082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082F03LogArgument q11EdgeS004G015082F03LogK q11EdgeS004G015082F03LogPositive q11EdgeS004G015082F03LogValue q11EdgeS004G015082F03LogK_exact q11EdgeS004G015082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F03LogArgument = N3.frac (970114104331081186362149364529471195401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (970114104331081186362149364529471195401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 970114104331081186362149364529471195400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082F03LogPositive.lo = N3.frac (3814650180945) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G015082F03LogPositive.hi = N3.frac (3814650180947) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G015082F03LogValue.lo = N3.frac (3814650180945) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G015082F03LogValue.hi = N3.frac (3814650180947) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3814650180945 : Int) * 1099511627776 = (3814650180945 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G015082F03LogPositive.lo = q11EdgeS004G015082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3814650180947 : Int) * 1099511627776 = (3814650180947 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G015082F03LogPositive.hi = q11EdgeS004G015082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082F03AtanMagnitude : Rat := ((10297869633501901183 : Rat) / 1320733526562500000)
def q11EdgeS004G015082F03AtanReduced : Rat := ((1320733526562500000 : Rat) / 10297869633501901183)
def q11EdgeS004G015082F03AtanRatio : Rat := ((-5014935527251901183 : Rat) / 42512212060570104732)
def q11EdgeS004G015082F03AtanDown : Rat := ((-64851717395 : Rat) / 549755813888)
def q11EdgeS004G015082F03AtanUp : Rat := ((-129703434789 : Rat) / 1099511627776)
def q11EdgeS004G015082F03AtanIndex : Nat := 1
theorem q11EdgeS004G015082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082F03AtanArgument = q11EdgeS004G015082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082F03AtanArgument = N3.frac (10297869633501901183) (1320733526562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt5 : (0 : Int) * 1320733526562500000 ≤ (10297869633501901183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10297869633501901183 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082F03AtanMagnitude = N3.frac (10297869633501901183) (1320733526562500000) := rfl
  have hInt8 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10297869633501901183 : Int) * 1320733526562500000 = (10297869633501901183 : Int) * 1320733526562500000 := rfl
  have hBridge11 : q11EdgeS004G015082F03AtanArgument = q11EdgeS004G015082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082F03AtanMagnitude = q11EdgeS004G015082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G015082F03AtanMagnitude = N3.frac (10297869633501901183) (1320733526562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt5 : (1 : Int) * 1320733526562500000 < (10297869633501901183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8977136106939401182 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10297869633501901183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10297869633501901183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1320733526562500000 * (10297869633501901183 : Int) = (1320733526562500000 : Int) * 1 * (10297869633501901183 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082F03AtanMagnitude) = N3.frac (1320733526562500000) (10297869633501901183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082F03AtanReduced = N3.frac (1320733526562500000) (10297869633501901183) := rfl
  have hInt14 : (10297869633501901183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10297869633501901183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1320733526562500000 : Int) * 10297869633501901183 = (1320733526562500000 : Int) * 10297869633501901183 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082F03AtanMagnitude) = q11EdgeS004G015082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082F03AtanIndex_exact : atIdx q11EdgeS004G015082F03AtanReduced = q11EdgeS004G015082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G015082F03AtanReduced = N3.frac (1320733526562500000) (10297869633501901183) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10297869633501901183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10297869633501901182 rfl
  have hInt12 : (1 : Int) * 10297869633501901183 ≤ (1320733526562500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267998578998098817 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10297869633501901183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10297869633501901182 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1320733526562500000 : Int) * 8 < (3 : Int) * 10297869633501901183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20327740688005703548 rfl
  have hBridge25 : q11EdgeS004G015082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G015082F03AtanIndex]
theorem q11EdgeS004G015082F03AtanRatio_exact : (q11EdgeS004G015082F03AtanReduced - (q11EdgeS004G015082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082F03AtanReduced * ((q11EdgeS004G015082F03AtanIndex : Rat) / 4)) = q11EdgeS004G015082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G015082F03AtanReduced = N3.frac (1320733526562500000) (10297869633501901183) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G015082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G015082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G015082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10297869633501901183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41191478534007604732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1320733526562500000 : Int) * 4 - (1 : Int) * 10297869633501901183) * (41191478534007604732 : Int) = (-5014935527251901183 : Int) * 10297869633501901183 * 4 := rfl
  have hBridge16 : (q11EdgeS004G015082F03AtanReduced - ((q11EdgeS004G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5014935527251901183) (41191478534007604732) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10297869633501901183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10297869633501901183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1320733526562500000 : Int) * (1 : Int) * (10297869633501901183 : Int) = (330183381640625000 : Int) * 10297869633501901183 * 4 := rfl
  have hBridge22 : (q11EdgeS004G015082F03AtanReduced * ((q11EdgeS004G015082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (330183381640625000) (10297869633501901183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10297869633501901183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10297869633501901183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10297869633501901183 + (330183381640625000 : Int) * 1) * (10297869633501901183 : Int) = (10628053015142526183 : Int) * 1 * 10297869633501901183 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082F03AtanReduced * ((q11EdgeS004G015082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10628053015142526183) (10297869633501901183) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (41191478534007604732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10297869633501901183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42512212060570104732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10628053015142526183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5014935527251901183 : Int) * 10297869633501901183 * (42512212060570104732 : Int) = (-5014935527251901183 : Int) * 41191478534007604732 * (10628053015142526183 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082F03AtanReduced - ((q11EdgeS004G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082F03AtanReduced * ((q11EdgeS004G015082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5014935527251901183) (42512212060570104732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082F03AtanRatio = N3.frac (-5014935527251901183) (42512212060570104732) := rfl
  have hInt35 : (42512212060570104732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (42512212060570104732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5014935527251901183 : Int) * 42512212060570104732 = (-5014935527251901183 : Int) * 42512212060570104732 := rfl
  have hBridge38 : ((q11EdgeS004G015082F03AtanReduced - ((q11EdgeS004G015082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082F03AtanReduced * ((q11EdgeS004G015082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082F03AtanDown_exact : rdn q11EdgeS004G015082F03AtanRatio = q11EdgeS004G015082F03AtanDown := by
  have hBridge1 : q11EdgeS004G015082F03AtanRatio = N3.frac (-5014935527251901183) (42512212060570104732) := rfl
  have hInt2 : 0 < (42512212060570104732 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-129703434790 : Int) * 42512212060570104732 ≤ (-5014935527251901183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16375431619402367272 rfl
  have hInt4 : (-5014935527251901183 : Int) * 1099511627776 < ((-129703434790 : Int)+1) * 42512212060570104732 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26136780441167737459 rfl
  have hBridge5 : (rdn q11EdgeS004G015082F03AtanRatio) = N3.frac (-129703434790) 1099511627776 := root129_rdn_cert (-129703434790 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129703434790 : Int) * 549755813888 = (-64851717395 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082F03AtanRatio) = q11EdgeS004G015082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082F03AtanUp_exact : rup q11EdgeS004G015082F03AtanRatio = q11EdgeS004G015082F03AtanUp := by
  have hBridge1 : q11EdgeS004G015082F03AtanRatio = N3.frac (-5014935527251901183) (42512212060570104732) := rfl
  have hInt2 : 0 < (42512212060570104732 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-129703434789 : Int)-1) * 42512212060570104732 < (-5014935527251901183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16375431619402367271 rfl
  have hInt4 : (-5014935527251901183 : Int) * 1099511627776 ≤ (-129703434789 : Int) * 42512212060570104732 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26136780441167737460 rfl
  have hBridge5 : (rup q11EdgeS004G015082F03AtanRatio) = N3.frac (-129703434789) 1099511627776 := root129_rup_cert (-129703434789 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082F03AtanUp = N3.frac (-129703434789) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129703434789 : Int) * 1099511627776 = (-129703434789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082F03AtanRatio) = q11EdgeS004G015082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082F03AtanH0 : Rat := ((1739518664021036431717162358651645128718424800801553897119631271229422810479736343387115784050814738529380727505681712457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G015082F03AtanH1 : Rat := ((1911460234831923372391039872792909558490814764147577708301606643151376825707738058099209361634591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G015082F03AtanH2 : Rat := ((18943511992098616092591807090787686131442958887511194669475649350844148637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G015082F03AtanH3 : Rat := ((8946280388520313662648683745040063098426120833839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G015082F03AtanH4 : Rat := ((3286694296698501720167759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G015082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082F03AtanP1 : Rat := ((4205745249080945586025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G015082F03AtanP2 : Rat := ((17688293100166945028710881278346930675300625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G015082F03AtanP3 : Rat := ((74392454670378399412119934921693612996747958687252883083673765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G015082F03AtanP4 : Rat := ((312875712797413555198879837064017663514538731688883409825875583561862047693434125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G015082F03AtanP5 : Rat := ((1315875542650536467191264357183738411013055338441142745734213058416659547000225761646842887715102472666015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G015082F03AtanP6 : Rat := ((5534237311884304931126717000645976921329899390902677247298354596713758797152435764628460195941038356600449821496392803867431640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G015082F03AtanH6_exact : hsum (-q11EdgeS004G015082F03AtanDown ^ 2) 6 0 = q11EdgeS004G015082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge8 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (-4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082F03AtanH5_exact : hsum (-q11EdgeS004G015082F03AtanDown ^ 2) 5 1 = q11EdgeS004G015082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge8 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (-4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4205745249080945586025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH6)) = q11EdgeS004G015082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F03AtanDown ^ 2) 5 0 q11EdgeS004G015082F03AtanH6 q11EdgeS004G015082F03AtanH5 q11EdgeS004G015082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b00afe9cf6bddfd0 : q11EdgeS004G015082F03AtanH4 = N3.frac (3286694296698501720167759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanH4_exact : hsum (-q11EdgeS004G015082F03AtanDown ^ 2) 4 2 = q11EdgeS004G015082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge8 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (-4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F03AtanH4 = N3.frac (3286694296698501720167759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b00afe9cf6bddfd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4205745249080945586025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4205745249080945586025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH5) = N3.frac (-4205745249080945586025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4205745249080945586025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3286694296698501720167759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH5)) = N3.frac (3286694296698501720167759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3286694296698501720167759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3286694296698501720167759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH5)) = q11EdgeS004G015082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F03AtanDown ^ 2) 4 1 q11EdgeS004G015082F03AtanH5 q11EdgeS004G015082F03AtanH4 q11EdgeS004G015082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_840725faddce2b22 : q11EdgeS004G015082F03AtanH3 = N3.frac (8946280388520313662648683745040063098426120833839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanH3_exact : hsum (-q11EdgeS004G015082F03AtanDown ^ 2) 3 3 = q11EdgeS004G015082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge8 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (-4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F03AtanH3 = N3.frac (8946280388520313662648683745040063098426120833839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_840725faddce2b22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F03AtanH4 = N3.frac (3286694296698501720167759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b00afe9cf6bddfd0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4205745249080945586025 : Int) * (3286694296698501720167759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13822998923521163390945165341705440813565967975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH4) = N3.frac (-13822998923521163390945165341705440813565967975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13822998923521163390945165341705440813565967975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8946280388520313662648683745040063098426120833839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH4)) = N3.frac (8946280388520313662648683745040063098426120833839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8946280388520313662648683745040063098426120833839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8946280388520313662648683745040063098426120833839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH4)) = q11EdgeS004G015082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F03AtanDown ^ 2) 3 2 q11EdgeS004G015082F03AtanH4 q11EdgeS004G015082F03AtanH3 q11EdgeS004G015082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_75f463323bb144de : q11EdgeS004G015082F03AtanH2 = N3.frac (18943511992098616092591807090787686131442958887511194669475649350844148637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanH2_exact : hsum (-q11EdgeS004G015082F03AtanDown ^ 2) 2 4 = q11EdgeS004G015082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge8 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (-4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F03AtanH2 = N3.frac (18943511992098616092591807090787686131442958887511194669475649350844148637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_75f463323bb144de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F03AtanH3 = N3.frac (8946280388520313662648683745040063098426120833839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_840725faddce2b22
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4205745249080945586025 : Int) * (8946280388520313662648683745040063098426120833839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-37625776240965345235467231888845684550303036669023372286973559505499975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH3) = N3.frac (-37625776240965345235467231888845684550303036669023372286973559505499975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-37625776240965345235467231888845684550303036669023372286973559505499975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18943511992098616092591807090787686131442958887511194669475649350844148637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH3)) = N3.frac (18943511992098616092591807090787686131442958887511194669475649350844148637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18943511992098616092591807090787686131442958887511194669475649350844148637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18943511992098616092591807090787686131442958887511194669475649350844148637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH3)) = q11EdgeS004G015082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F03AtanDown ^ 2) 2 3 q11EdgeS004G015082F03AtanH3 q11EdgeS004G015082F03AtanH2 q11EdgeS004G015082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4e073ecb392a1883 : q11EdgeS004G015082F03AtanH1 = N3.frac (1911460234831923372391039872792909558490814764147577708301606643151376825707738058099209361634591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanH1_exact : hsum (-q11EdgeS004G015082F03AtanDown ^ 2) 1 5 = q11EdgeS004G015082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge8 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (-4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F03AtanH1 = N3.frac (1911460234831923372391039872792909558490814764147577708301606643151376825707738058099209361634591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4e073ecb392a1883
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F03AtanH2 = N3.frac (18943511992098616092591807090787686131442958887511194669475649350844148637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_75f463323bb144de
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4205745249080945586025 : Int) * (18943511992098616092591807090787686131442958887511194669475649350844148637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-15934317112335334770092994883522232420219394697683189580294182656954254977136813210572833999585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH2) = N3.frac (-15934317112335334770092994883522232420219394697683189580294182656954254977136813210572833999585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-15934317112335334770092994883522232420219394697683189580294182656954254977136813210572833999585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1911460234831923372391039872792909558490814764147577708301606643151376825707738058099209361634591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH2)) = N3.frac (1911460234831923372391039872792909558490814764147577708301606643151376825707738058099209361634591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1911460234831923372391039872792909558490814764147577708301606643151376825707738058099209361634591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1911460234831923372391039872792909558490814764147577708301606643151376825707738058099209361634591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH2)) = q11EdgeS004G015082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F03AtanDown ^ 2) 1 4 q11EdgeS004G015082F03AtanH2 q11EdgeS004G015082F03AtanH1 q11EdgeS004G015082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f138d33937a426d7 : q11EdgeS004G015082F03AtanH0 = N3.frac (1739518664021036431717162358651645128718424800801553897119631271229422810479736343387115784050814738529380727505681712457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanH0_exact : hsum (-q11EdgeS004G015082F03AtanDown ^ 2) 0 6 = q11EdgeS004G015082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge8 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (-4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082F03AtanH0 = N3.frac (1739518664021036431717162358651645128718424800801553897119631271229422810479736343387115784050814738529380727505681712457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f138d33937a426d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082F03AtanH1 = N3.frac (1911460234831923372391039872792909558490814764147577708301606643151376825707738058099209361634591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4e073ecb392a1883
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4205745249080945586025 : Int) * (1911460234831923372391039872792909558490814764147577708301606643151376825707738058099209361634591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-8039114801451510305837627869924430764471795322129593497211437835683441529707941650329752885841039971674837120406190775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH1) = N3.frac (-8039114801451510305837627869924430764471795322129593497211437835683441529707941650329752885841039971674837120406190775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-8039114801451510305837627869924430764471795322129593497211437835683441529707941650329752885841039971674837120406190775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1739518664021036431717162358651645128718424800801553897119631271229422810479736343387115784050814738529380727505681712457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH1)) = N3.frac (1739518664021036431717162358651645128718424800801553897119631271229422810479736343387115784050814738529380727505681712457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1739518664021036431717162358651645128718424800801553897119631271229422810479736343387115784050814738529380727505681712457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1739518664021036431717162358651645128718424800801553897119631271229422810479736343387115784050814738529380727505681712457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082F03AtanDown ^ 2)) * q11EdgeS004G015082F03AtanH1)) = q11EdgeS004G015082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082F03AtanDown ^ 2) 0 5 q11EdgeS004G015082F03AtanH1 q11EdgeS004G015082F03AtanH0 q11EdgeS004G015082F03AtanH1_exact hBridge33
theorem q11EdgeS004G015082F03AtanP0_exact : (q11EdgeS004G015082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G015082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_81e894966f598a67 : q11EdgeS004G015082F03AtanP1 = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanP1_exact : (q11EdgeS004G015082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G015082F03AtanP1 = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_81e894966f598a67
  have hBridge2 : q11EdgeS004G015082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge10 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4205745249080945586025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F03AtanP0 * (q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4205745249080945586025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4205745249080945586025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F03AtanP0 * (q11EdgeS004G015082F03AtanDown ^ 2)) = q11EdgeS004G015082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03AtanDown ^ 2) 0 q11EdgeS004G015082F03AtanP0 q11EdgeS004G015082F03AtanP1 q11EdgeS004G015082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f0051a07ddee743d : q11EdgeS004G015082F03AtanP2 = N3.frac (17688293100166945028710881278346930675300625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanP2_exact : (q11EdgeS004G015082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G015082F03AtanP2 = N3.frac (17688293100166945028710881278346930675300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0051a07ddee743d
  have hBridge2 : q11EdgeS004G015082F03AtanP1 = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_81e894966f598a67
  have hBridge3 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge10 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4205745249080945586025 : Int) * (4205745249080945586025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (17688293100166945028710881278346930675300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F03AtanP1 * (q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (17688293100166945028710881278346930675300625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17688293100166945028710881278346930675300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (17688293100166945028710881278346930675300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F03AtanP1 * (q11EdgeS004G015082F03AtanDown ^ 2)) = q11EdgeS004G015082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03AtanDown ^ 2) 1 q11EdgeS004G015082F03AtanP1 q11EdgeS004G015082F03AtanP2 q11EdgeS004G015082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7d6a98f0c8eb5d3b : q11EdgeS004G015082F03AtanP3 = N3.frac (74392454670378399412119934921693612996747958687252883083673765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanP3_exact : (q11EdgeS004G015082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G015082F03AtanP3 = N3.frac (74392454670378399412119934921693612996747958687252883083673765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7d6a98f0c8eb5d3b
  have hBridge2 : q11EdgeS004G015082F03AtanP2 = N3.frac (17688293100166945028710881278346930675300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0051a07ddee743d
  have hBridge3 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge10 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17688293100166945028710881278346930675300625 : Int) * (4205745249080945586025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (74392454670378399412119934921693612996747958687252883083673765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F03AtanP2 * (q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (74392454670378399412119934921693612996747958687252883083673765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74392454670378399412119934921693612996747958687252883083673765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (74392454670378399412119934921693612996747958687252883083673765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F03AtanP2 * (q11EdgeS004G015082F03AtanDown ^ 2)) = q11EdgeS004G015082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03AtanDown ^ 2) 2 q11EdgeS004G015082F03AtanP2 q11EdgeS004G015082F03AtanP3 q11EdgeS004G015082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d1e30a8c81cb1576 : q11EdgeS004G015082F03AtanP4 = N3.frac (312875712797413555198879837064017663514538731688883409825875583561862047693434125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanP4_exact : (q11EdgeS004G015082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G015082F03AtanP4 = N3.frac (312875712797413555198879837064017663514538731688883409825875583561862047693434125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1e30a8c81cb1576
  have hBridge2 : q11EdgeS004G015082F03AtanP3 = N3.frac (74392454670378399412119934921693612996747958687252883083673765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7d6a98f0c8eb5d3b
  have hBridge3 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge10 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74392454670378399412119934921693612996747958687252883083673765625 : Int) * (4205745249080945586025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (312875712797413555198879837064017663514538731688883409825875583561862047693434125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F03AtanP3 * (q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (312875712797413555198879837064017663514538731688883409825875583561862047693434125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (312875712797413555198879837064017663514538731688883409825875583561862047693434125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (312875712797413555198879837064017663514538731688883409825875583561862047693434125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F03AtanP3 * (q11EdgeS004G015082F03AtanDown ^ 2)) = q11EdgeS004G015082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03AtanDown ^ 2) 3 q11EdgeS004G015082F03AtanP3 q11EdgeS004G015082F03AtanP4 q11EdgeS004G015082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c65b06bf8b3575e : q11EdgeS004G015082F03AtanP5 = N3.frac (1315875542650536467191264357183738411013055338441142745734213058416659547000225761646842887715102472666015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanP5_exact : (q11EdgeS004G015082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G015082F03AtanP5 = N3.frac (1315875542650536467191264357183738411013055338441142745734213058416659547000225761646842887715102472666015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3c65b06bf8b3575e
  have hBridge2 : q11EdgeS004G015082F03AtanP4 = N3.frac (312875712797413555198879837064017663514538731688883409825875583561862047693434125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1e30a8c81cb1576
  have hBridge3 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge10 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (312875712797413555198879837064017663514538731688883409825875583561862047693434125390625 : Int) * (4205745249080945586025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1315875542650536467191264357183738411013055338441142745734213058416659547000225761646842887715102472666015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F03AtanP4 * (q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (1315875542650536467191264357183738411013055338441142745734213058416659547000225761646842887715102472666015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1315875542650536467191264357183738411013055338441142745734213058416659547000225761646842887715102472666015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1315875542650536467191264357183738411013055338441142745734213058416659547000225761646842887715102472666015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F03AtanP4 * (q11EdgeS004G015082F03AtanDown ^ 2)) = q11EdgeS004G015082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03AtanDown ^ 2) 4 q11EdgeS004G015082F03AtanP4 q11EdgeS004G015082F03AtanP5 q11EdgeS004G015082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b03803c3bb2faa43 : q11EdgeS004G015082F03AtanP6 = N3.frac (5534237311884304931126717000645976921329899390902677247298354596713758797152435764628460195941038356600449821496392803867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanP6_exact : (q11EdgeS004G015082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G015082F03AtanP6 = N3.frac (5534237311884304931126717000645976921329899390902677247298354596713758797152435764628460195941038356600449821496392803867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b03803c3bb2faa43
  have hBridge2 : q11EdgeS004G015082F03AtanP5 = N3.frac (1315875542650536467191264357183738411013055338441142745734213058416659547000225761646842887715102472666015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3c65b06bf8b3575e
  have hBridge3 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64851717395 : Int) * (-64851717395 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4205745249080945586025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082F03AtanDown ^ 2) = (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanDown) := pow_two q11EdgeS004G015082F03AtanDown
  have hBridge10 : (q11EdgeS004G015082F03AtanDown ^ 2) = N3.frac (4205745249080945586025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1315875542650536467191264357183738411013055338441142745734213058416659547000225761646842887715102472666015625 : Int) * (4205745249080945586025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5534237311884304931126717000645976921329899390902677247298354596713758797152435764628460195941038356600449821496392803867431640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082F03AtanP5 * (q11EdgeS004G015082F03AtanDown ^ 2)) = N3.frac (5534237311884304931126717000645976921329899390902677247298354596713758797152435764628460195941038356600449821496392803867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5534237311884304931126717000645976921329899390902677247298354596713758797152435764628460195941038356600449821496392803867431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5534237311884304931126717000645976921329899390902677247298354596713758797152435764628460195941038356600449821496392803867431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082F03AtanP5 * (q11EdgeS004G015082F03AtanDown ^ 2)) = q11EdgeS004G015082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082F03AtanDown ^ 2) 5 q11EdgeS004G015082F03AtanP5 q11EdgeS004G015082F03AtanP6 q11EdgeS004G015082F03AtanP5_exact hBridge19
def q11EdgeS004G015082F03AtanSeries : QI := ⟨((-443234531907706818773120684461715156546073878701403668949378908634656258608477112803539599122313550376060948359402675730557283163817417724147587657917979455 : Rat) / (9009 * 2 ^ 507)), ((-443234531903776291683291477706710754087092685324691437443627639000971905913640361817289767909564352481216591829824880552469339976702742305310672533122524353 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G015082F03AtanShifted : QI := ⟨((229592597186037623821438314921032382354034319061739309397255248215318031085988143087425963012850162040841203697108957206546760996484343455627631659470237197620791170095797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((229592597187911845192792723474898628595775543745150197468747023752351902350961413409107661321762670261261021562761707812769706090719193252326086001566688369276667232724299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G015082F03AtanPositive : QI := ⟨((2597723440221816783954298173481326768978618110299274431179663904796551558853225800044091306903321234949514958173304343750978977437080134800298886163791581179488581758016181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2597723440223691005334652208495927982904364714004511442530672198947111422149587916781537796890642469080867204097356774091019164394506265322010169566014338963088255643231563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G015082F03AtanValue : QI := ⟨((793429355299 : Rat) / 549755813888), ((198357338825 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_328e82177f91764b : q11EdgeS004G015082F03AtanSeries.lo = N3.frac (-443234531907706818773120684461715156546073878701403668949378908634656258608477112803539599122313550376060948359402675730557283163817417724147587657917979455) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77091f9796cce77d : q11EdgeS004G015082F03AtanSeries.hi = N3.frac (-443234531903776291683291477706710754087092685324691437443627639000971905913640361817289767909564352481216591829824880552469339976702742305310672533122524353) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanSeries_exact : atser q11EdgeS004G015082F03AtanRatio = q11EdgeS004G015082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082F03AtanRatio q11EdgeS004G015082F03AtanDown q11EdgeS004G015082F03AtanUp q11EdgeS004G015082F03AtanH0 q11EdgeS004G015082F03AtanP6 q11EdgeS004G015082F03AtanSeries
    q11EdgeS004G015082F03AtanDown_exact q11EdgeS004G015082F03AtanUp_exact q11EdgeS004G015082F03AtanH0_exact q11EdgeS004G015082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F03AtanDown = N3.frac (-64851717395) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G015082F03AtanUp = N3.frac (-129703434789) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082F03AtanH0 = N3.frac (1739518664021036431717162358651645128718424800801553897119631271229422810479736343387115784050814738529380727505681712457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f138d33937a426d7
  have hBridge7 : q11EdgeS004G015082F03AtanP6 = N3.frac (5534237311884304931126717000645976921329899390902677247298354596713758797152435764628460195941038356600449821496392803867431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b03803c3bb2faa43
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-64851717395 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64851717394 rfl
  have hBridge11 : q11EdgeS004G015082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-64851717395 : Int) * (1739518664021036431717162358651645128718424800801553897119631271229422810479736343387115784050814738529380727505681712457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-112810772802420209004720627854608123139475683711141542812863231708375122314198505715451909911407285742608216844557973673081015089515 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanH0) = N3.frac (-112810772802420209004720627854608123139475683711141542812863231708375122314198505715451909911407285742608216844557973673081015089515) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G015082F03AtanDown) = N3.frac (64851717395) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-64851717395) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (64851717395 : Int) * (5534237311884304931126717000645976921329899390902677247298354596713758797152435764628460195941038356600449821496392803867431640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (358904794147185418329434789860034927745778782862603058790689419554579881221124894943575637801174545585107604753562262128322339802293701171875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G015082F03AtanDown) * q11EdgeS004G015082F03AtanP6) = N3.frac (358904794147185418329434789860034927745778782862603058790689419554579881221124894943575637801174545585107604753562262128322339802293701171875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (358904794147185418329434789860034927745778782862603058790689419554579881221124894943575637801174545585107604753562262128322339802293701171875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (358904794147185418329434789860034927745778782862603058790689419554579881221124894943575637801174545585107604753562262128322339802293701171875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G015082F03AtanDown) * q11EdgeS004G015082F03AtanP6) / (13 : Rat)) = N3.frac (358904794147185418329434789860034927745778782862603058790689419554579881221124894943575637801174545585107604753562262128322339802293701171875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-112810772802420209004720627854608123139475683711141542812863231708375122314198505715451909911407285742608216844557973673081015089515 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (358904794147185418329434789860034927745778782862603058790689419554579881221124894943575637801174545585107604753562262128322339802293701171875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-443234531907706818773120684461715156546073878701403668949378908634656258608477112803539599122313550376060948359402675730557283163817417724147587657917979455 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanH0) - (((-q11EdgeS004G015082F03AtanDown) * q11EdgeS004G015082F03AtanP6) / (13 : Rat))) = N3.frac (-443234531907706818773120684461715156546073878701403668949378908634656258608477112803539599122313550376060948359402675730557283163817417724147587657917979455) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-112810772802420209004720627854608123139475683711141542812863231708375122314198505715451909911407285742608216844557973673081015089515 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (358904794147185418329434789860034927745778782862603058790689419554579881221124894943575637801174545585107604753562262128322339802293701171875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-443234531907209376728432685471910559927327870291548019556331340795172363072974465088167120017921754542068520439221716590368845868507562961181608588093760705 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanH0) + (((-q11EdgeS004G015082F03AtanDown) * q11EdgeS004G015082F03AtanP6) / (13 : Rat))) = N3.frac (-443234531907209376728432685471910559927327870291548019556331340795172363072974465088167120017921754542068520439221716590368845868507562961181608588093760705) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-129703434789 : Int) * 549755813888 - (-64851717395 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G015082F03AtanUp - q11EdgeS004G015082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-443234531907209376728432685471910559927327870291548019556331340795172363072974465088167120017921754542068520439221716590368845868507562961181608588093760705 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-443234531903776291683291477706710754087092685324691437443627639000971905913640361817289767909564352481216591829824880552469339976702742305310672533122524353 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanH0) + (((-q11EdgeS004G015082F03AtanDown) * q11EdgeS004G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G015082F03AtanUp - q11EdgeS004G015082F03AtanDown)) = N3.frac (-443234531903776291683291477706710754087092685324691437443627639000971905913640361817289767909564352481216591829824880552469339976702742305310672533122524353) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G015082F03AtanSeries.lo = N3.frac (-443234531907706818773120684461715156546073878701403668949378908634656258608477112803539599122313550376060948359402675730557283163817417724147587657917979455) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_328e82177f91764b
  have hBridge53 : q11EdgeS004G015082F03AtanSeries.hi = N3.frac (-443234531903776291683291477706710754087092685324691437443627639000971905913640361817289767909564352481216591829824880552469339976702742305310672533122524353) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77091f9796cce77d
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-443234531907706818773120684461715156546073878701403668949378908634656258608477112803539599122313550376060948359402675730557283163817417724147587657917979455 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-443234531907706818773120684461715156546073878701403668949378908634656258608477112803539599122313550376060948359402675730557283163817417724147587657917979455 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanH0) - (((-q11EdgeS004G015082F03AtanDown) * q11EdgeS004G015082F03AtanP6) / (13 : Rat))) = q11EdgeS004G015082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-443234531903776291683291477706710754087092685324691437443627639000971905913640361817289767909564352481216591829824880552469339976702742305310672533122524353 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-443234531903776291683291477706710754087092685324691437443627639000971905913640361817289767909564352481216591829824880552469339976702742305310672533122524353 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G015082F03AtanDown * q11EdgeS004G015082F03AtanH0) + (((-q11EdgeS004G015082F03AtanDown) * q11EdgeS004G015082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G015082F03AtanUp - q11EdgeS004G015082F03AtanDown)) = q11EdgeS004G015082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dbdeaef2b0be588d : q11EdgeS004G015082F03AtanShifted.lo = N3.frac (229592597186037623821438314921032382354034319061739309397255248215318031085988143087425963012850162040841203697108957206546760996484343455627631659470237197620791170095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e72ddbe9cb85d40e : q11EdgeS004G015082F03AtanShifted.hi = N3.frac (229592597187911845192792723474898628595775543745150197468747023752351902350961413409107661321762670261261021562761707812769706090719193252326086001566688369276667232724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanShifted_exact : atanS q11EdgeS004G015082F03AtanReduced = q11EdgeS004G015082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082F03AtanReduced q11EdgeS004G015082F03AtanRatio q11EdgeS004G015082F03AtanIndex q11EdgeS004G015082F03AtanSeries q11EdgeS004G015082F03AtanShifted
    q11EdgeS004G015082F03AtanIndex_exact q11EdgeS004G015082F03AtanRatio_exact q11EdgeS004G015082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082F03AtanSeries.lo = N3.frac (-443234531907706818773120684461715156546073878701403668949378908634656258608477112803539599122313550376060948359402675730557283163817417724147587657917979455) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_328e82177f91764b
  have hBridge9 : q11EdgeS004G015082F03AtanSeries.hi = N3.frac (-443234531903776291683291477706710754087092685324691437443627639000971905913640361817289767909564352481216591829824880552469339976702742305310672533122524353) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_77091f9796cce77d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-443234531907706818773120684461715156546073878701403668949378908634656258608477112803539599122313550376060948359402675730557283163817417724147587657917979455 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (229592597186037623821438314921032382354034319061739309397255248215318031085988143087425963012850162040841203697108957206546760996484343455627631659470237197620791170095797 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G015082F03AtanSeries.lo) = N3.frac (229592597186037623821438314921032382354034319061739309397255248215318031085988143087425963012850162040841203697108957206546760996484343455627631659470237197620791170095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-443234531903776291683291477706710754087092685324691437443627639000971905913640361817289767909564352481216591829824880552469339976702742305310672533122524353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (229592597187911845192792723474898628595775543745150197468747023752351902350961413409107661321762670261261021562761707812769706090719193252326086001566688369276667232724299 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G015082F03AtanSeries.hi) = N3.frac (229592597187911845192792723474898628595775543745150197468747023752351902350961413409107661321762670261261021562761707812769706090719193252326086001566688369276667232724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082F03AtanShifted.lo = N3.frac (229592597186037623821438314921032382354034319061739309397255248215318031085988143087425963012850162040841203697108957206546760996484343455627631659470237197620791170095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbdeaef2b0be588d
  have hBridge21 : q11EdgeS004G015082F03AtanShifted.hi = N3.frac (229592597187911845192792723474898628595775543745150197468747023752351902350961413409107661321762670261261021562761707812769706090719193252326086001566688369276667232724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e72ddbe9cb85d40e
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (229592597186037623821438314921032382354034319061739309397255248215318031085988143087425963012850162040841203697108957206546760996484343455627631659470237197620791170095797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (229592597186037623821438314921032382354034319061739309397255248215318031085988143087425963012850162040841203697108957206546760996484343455627631659470237197620791170095797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G015082F03AtanSeries.lo) = q11EdgeS004G015082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (229592597187911845192792723474898628595775543745150197468747023752351902350961413409107661321762670261261021562761707812769706090719193252326086001566688369276667232724299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (229592597187911845192792723474898628595775543745150197468747023752351902350961413409107661321762670261261021562761707812769706090719193252326086001566688369276667232724299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G015082F03AtanSeries.hi) = q11EdgeS004G015082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_da9076e25d366afd : q11EdgeS004G015082F03AtanPositive.lo = N3.frac (2597723440221816783954298173481326768978618110299274431179663904796551558853225800044091306903321234949514958173304343750978977437080134800298886163791581179488581758016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3cb8048af21dc0d2 : q11EdgeS004G015082F03AtanPositive.hi = N3.frac (2597723440223691005334652208495927982904364714004511442530672198947111422149587916781537796890642469080867204097356774091019164394506265322010169566014338963088255643231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G015082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082F03AtanPositive_exact : atanP q11EdgeS004G015082F03AtanMagnitude = q11EdgeS004G015082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082F03AtanMagnitude q11EdgeS004G015082F03AtanReduced q11EdgeS004G015082F03AtanShifted q11EdgeS004G015082F03AtanPositive
    q11EdgeS004G015082F03AtanReduced_exact q11EdgeS004G015082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F03AtanMagnitude = N3.frac (10297869633501901183) (1320733526562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt7 : (1 : Int) * 1320733526562500000 < (10297869633501901183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8977136106939401182 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082F03AtanShifted.lo = N3.frac (229592597186037623821438314921032382354034319061739309397255248215318031085988143087425963012850162040841203697108957206546760996484343455627631659470237197620791170095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbdeaef2b0be588d
  have hBridge24 : q11EdgeS004G015082F03AtanShifted.hi = N3.frac (229592597187911845192792723474898628595775543745150197468747023752351902350961413409107661321762670261261021562761707812769706090719193252326086001566688369276667232724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e72ddbe9cb85d40e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (229592597187911845192792723474898628595775543745150197468747023752351902350961413409107661321762670261261021562761707812769706090719193252326086001566688369276667232724299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2597723440221816783954298173481326768978618110299274431179663904796551558853225800044091306903321234949514958173304343750978977437080134800298886163791581179488581758016181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082F03AtanShifted.hi) = N3.frac (2597723440221816783954298173481326768978618110299274431179663904796551558853225800044091306903321234949514958173304343750978977437080134800298886163791581179488581758016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (229592597186037623821438314921032382354034319061739309397255248215318031085988143087425963012850162040841203697108957206546760996484343455627631659470237197620791170095797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2597723440223691005334652208495927982904364714004511442530672198947111422149587916781537796890642469080867204097356774091019164394506265322010169566014338963088255643231563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082F03AtanShifted.lo) = N3.frac (2597723440223691005334652208495927982904364714004511442530672198947111422149587916781537796890642469080867204097356774091019164394506265322010169566014338963088255643231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082F03AtanPositive.lo = N3.frac (2597723440221816783954298173481326768978618110299274431179663904796551558853225800044091306903321234949514958173304343750978977437080134800298886163791581179488581758016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da9076e25d366afd
  have hBridge46 : q11EdgeS004G015082F03AtanPositive.hi = N3.frac (2597723440223691005334652208495927982904364714004511442530672198947111422149587916781537796890642469080867204097356774091019164394506265322010169566014338963088255643231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3cb8048af21dc0d2
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2597723440221816783954298173481326768978618110299274431179663904796551558853225800044091306903321234949514958173304343750978977437080134800298886163791581179488581758016181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2597723440221816783954298173481326768978618110299274431179663904796551558853225800044091306903321234949514958173304343750978977437080134800298886163791581179488581758016181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082F03AtanShifted.hi) = q11EdgeS004G015082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2597723440223691005334652208495927982904364714004511442530672198947111422149587916781537796890642469080867204097356774091019164394506265322010169566014338963088255643231563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2597723440223691005334652208495927982904364714004511442530672198947111422149587916781537796890642469080867204097356774091019164394506265322010169566014338963088255643231563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082F03AtanShifted.lo) = q11EdgeS004G015082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082F03AtanValue_exact : atanI q11EdgeS004G015082F03AtanArgument = q11EdgeS004G015082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082F03AtanArgument q11EdgeS004G015082F03AtanMagnitude q11EdgeS004G015082F03AtanPositive q11EdgeS004G015082F03AtanValue
    q11EdgeS004G015082F03AtanMagnitude_exact q11EdgeS004G015082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F03AtanArgument = N3.frac (10297869633501901183) (1320733526562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt7 : (0 : Int) * 1320733526562500000 ≤ (10297869633501901183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10297869633501901183 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082F03AtanPositive.lo = N3.frac (2597723440221816783954298173481326768978618110299274431179663904796551558853225800044091306903321234949514958173304343750978977437080134800298886163791581179488581758016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da9076e25d366afd
  have hBridge10 : q11EdgeS004G015082F03AtanPositive.hi = N3.frac (2597723440223691005334652208495927982904364714004511442530672198947111422149587916781537796890642469080867204097356774091019164394506265322010169566014338963088255643231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3cb8048af21dc0d2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1586858710598 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2597723440221816783954298173481326768978618110299274431179663904796551558853225800044091306903321234949514958173304343750978977437080134800298886163791581179488581758016181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1053783743232890181861135162528325013883860880383234575614470017070348184113569292539431751691676921905844760268643203356930585002741178586934048313488551962030907857043456 rfl
  have hInt13 : (2597723440221816783954298173481326768978618110299274431179663904796551558853225800044091306903321234949514958173304343750978977437080134800298886163791581179488581758016181 : Int) * 1099511627776 < ((1586858710598 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 746141548914103354939940641836899642019442842321963830663299266082610151568175889647053859988259024857603612369612941645635227022520143801825516203887448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G015082F03AtanPositive.lo) = N3.frac (1586858710598) 1099511627776 := root129_rdn_cert (1586858710598 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1586858710600 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2597723440223691005334652208495927982904364714004511442530672198947111422149587916781537796890642469080867204097356774091019164394506265322010169566014338963088255643231563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1314586651811543311133940009166347794029296404106554569695795248632537921562548730010201881584058287130745341176822209169334354181289178882170230993563942237953751030693887 rfl
  have hInt17 : (2597723440223691005334652208495927982904364714004511442530672198947111422149587916781537796890642469080867204097356774091019164394506265322010169566014338963088255643231563 : Int) * 1099511627776 ≤ (1586858710600 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 485338640335450225667135795198876861874007318598643836581974034520420414119196452176283730095877659632703031461433935833231457843972143506589333523812057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G015082F03AtanPositive.hi) = N3.frac (1586858710600) 1099511627776 := root129_rup_cert (1586858710600 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082F03AtanValue.lo = N3.frac (793429355299) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G015082F03AtanValue.hi = N3.frac (198357338825) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1586858710598 : Int) * 549755813888 = (793429355299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082F03AtanPositive.lo) = q11EdgeS004G015082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1586858710600 : Int) * 137438953472 = (198357338825 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082F03AtanPositive.hi) = q11EdgeS004G015082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082F03 : EV := ⟨⟨((5684901457643 : Rat) / 1099511627776), ((1421225364413 : Rat) / 274877906944)⟩, ⟨((3814650180945 : Rat) / 2199023255552), ((3814650180947 : Rat) / 2199023255552)⟩, ⟨((793429355299 : Rat) / 549755813888), ((198357338825 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G015082F03AtU_exact : edge q11EdgeS004G015082F03U q11EdgeS004G015082Y = q11EdgeS004G015082F03 := by
  refine q11Edge082_exact q11EdgeS004G015082F03U q11EdgeS004G015082Y q11EdgeS004G015082F03LogArgument q11EdgeS004G015082F03AtanArgument q11EdgeS004G015082F03LogValue q11EdgeS004G015082F03AtanValue q11EdgeS004G015082F03
    q11EdgeS004G015082F03LogArgument_exact q11EdgeS004G015082F03AtanArgument_exact q11EdgeS004G015082F03LogValue_exact q11EdgeS004G015082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082F03U = N3.frac (30893608900505703549) (5495913327066005000) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (5495913327066005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5495913327066004999 rfl
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (30893608900505703549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30893608900505703549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082F03LogValue.lo = N3.frac (3814650180945) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G015082F03LogValue.hi = N3.frac (3814650180947) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3814650180945 : Int) * (2199023255552 : Int) = (3814650180945 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.lo) = N3.frac (3814650180945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3814650180947 : Int) * (2199023255552 : Int) = (3814650180947 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.hi) = N3.frac (3814650180947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082F03AtanValue.lo = N3.frac (793429355299) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G015082F03AtanValue.hi = N3.frac (198357338825) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3814650180945 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1615626925393 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.lo) - (1 : Rat)) = N3.frac (1615626925393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30893608900505703549 : Int) * (1615626925393 : Int) * (12085641216716310071486709760000 : Int) = (49912546362217849067731198319757 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.lo) - (1 : Rat))) = N3.frac (49912546362217849067731198319757) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (793429355299 : Int) * (151070515208953875893583872 : Int) = (157186312575338859994453125 : Int) * 1099182665413201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082F03AtanValue.lo) = N3.frac (157186312575338859994453125) (151070515208953875893583872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((49912546362217849067731198319757 : Int) * 151070515208953875893583872 + (157186312575338859994453125 : Int) * 12085641216716310071486709760000) * (12085641216716310071486709760000 : Int) = (62487451368244957867287448319757 : Int) * 12085641216716310071486709760000 * 151070515208953875893583872 := rfl
  have hBridge57 : ((q11EdgeS004G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F03AtanValue.lo)) = N3.frac (62487451368244957867287448319757) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3814650180947 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1615626925395 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.hi) - (1 : Rat)) = N3.frac (1615626925395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2417128243343262014297341952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30893608900505703549 : Int) * (1615626925395 : Int) * (2417128243343262014297341952000 : Int) = (9982509272455927257106441945371 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.hi) - (1 : Rat))) = N3.frac (9982509272455927257106441945371) (2417128243343262014297341952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37767628802238468973395968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (198357338825 : Int) * (37767628802238468973395968 : Int) = (39296578143884242505859375 : Int) * 1099182665413201 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082F03AtanValue.hi) = N3.frac (39296578143884242505859375) (37767628802238468973395968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2417128243343262014297341952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37767628802238468973395968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2417128243343262014297341952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((9982509272455927257106441945371 : Int) * 37767628802238468973395968 + (39296578143884242505859375 : Int) * 2417128243343262014297341952000) * (2417128243343262014297341952000 : Int) = (12497490273664518777481441945371 : Int) * 2417128243343262014297341952000 * 37767628802238468973395968 := rfl
  have hBridge77 : ((q11EdgeS004G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F03AtanValue.hi)) = N3.frac (12497490273664518777481441945371) (2417128243343262014297341952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12085641216716310071486709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5684901457643 : Int) * 12085641216716310071486709760000 ≤ (62487451368244957867287448319757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11780837558601837023420515090432 rfl
  have hInt80 : (62487451368244957867287448319757 : Int) * 1099511627776 < ((5684901457643 : Int)+1) * 12085641216716310071486709760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304803658114473048066194669567 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F03AtanValue.lo))) = N3.frac (5684901457643) 1099511627776 := root129_rdn_cert (5684901457643 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2417128243343262014297341952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5684901457652 : Int)-1) * 2417128243343262014297341952000 < (12497490273664518777481441945371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91482936160101526918603472895 rfl
  have hInt84 : (12497490273664518777481441945371 : Int) * 1099511627776 ≤ (5684901457652 : Int) * 2417128243343262014297341952000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2325645307183160487378738479104 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F03AtanValue.hi))) = N3.frac (5684901457652) 1099511627776 := root129_rup_cert (5684901457652 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082F03.g.lo = N3.frac (5684901457643) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5684901457643 : Int) * 1099511627776 = (5684901457643 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F03AtanValue.lo))) = q11EdgeS004G015082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082F03.g.hi = N3.frac (1421225364413) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5684901457652 : Int) * 274877906944 = (1421225364413 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082F03AtanValue.hi))) = q11EdgeS004G015082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082F03.l.lo = N3.frac (3814650180945) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3814650180945 : Int) * 2199023255552 = (3814650180945 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.lo) = q11EdgeS004G015082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082F03.l.hi = N3.frac (3814650180947) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3814650180947 : Int) * 2199023255552 = (3814650180947 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082F03LogValue.hi) = q11EdgeS004G015082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082F03.a.lo = N3.frac (793429355299) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (793429355299 : Int) * 549755813888 = (793429355299 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G015082F03AtanValue.lo = q11EdgeS004G015082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082F03.a.hi = N3.frac (198357338825) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (198357338825 : Int) * 137438953472 = (198357338825 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G015082F03AtanValue.hi = q11EdgeS004G015082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082F03_exact : edge (q11EdgeS004G015082X + frequencyEdge 3) q11EdgeS004G015082Y = q11EdgeS004G015082F03 := by
  rw [q11EdgeS004G015082F03U_exact]
  exact q11EdgeS004G015082F03AtU_exact

end Li2Lean.P0.Q11Data
end
