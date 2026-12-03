/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G020.Coordinates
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
def q11EdgeS004G020082F01U : Rat := ((20554690021024843490789 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082F01LogArgument : Rat := ((442361516633186030797418044632172583127842521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082F01AtanArgument : Rat := ((20554690021024843490789 : Rat) / 4457155457550000000000)
theorem q11EdgeS004G020082F01U_exact : q11EdgeS004G020082X + frequencyEdge 1 = q11EdgeS004G020082F01U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 2 + (3 : Int) * 5757660409708729805000) * (5757660409708729805000 : Int) = (20554690021024843490789 : Int) * 5757660409708729805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G020082X + frequencyEdge 1) = N3.frac (20554690021024843490789) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082F01U = N3.frac (20554690021024843490789) (5757660409708729805000) := rfl
  have hInt9 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20554690021024843490789 : Int) * 5757660409708729805000 = (20554690021024843490789 : Int) * 5757660409708729805000 := rfl
  have hBridge12 : (q11EdgeS004G020082X + frequencyEdge 1) = q11EdgeS004G020082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082F01LogArgument_exact : q11EdgeS004G020082F01U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082F01LogArgument := by
  have hBridge1 : q11EdgeS004G020082F01U = N3.frac (20554690021024843490789) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20554690021024843490789 : Int) * (20554690021024843490789 : Int) * (33150653393527298359355878426495338025000000 : Int) = (422495281860418280945415544632172583127842521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082F01U * q11EdgeS004G020082F01U) = N3.frac (422495281860418280945415544632172583127842521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01U ^ 2) = (q11EdgeS004G020082F01U * q11EdgeS004G020082F01U) := pow_two q11EdgeS004G020082F01U
  have hBridge8 : (q11EdgeS004G020082F01U ^ 2) = N3.frac (422495281860418280945415544632172583127842521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt10 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891431091510000000 : Int) * (891431091510000000 : Int) * (1326026135741091934374235137059813521 : Int) = (794649390910709994080100000000000000 : Int) * 1151532081941745961 * 1151532081941745961 := rfl
  have hBridge14 : (q11EdgeS004G020082Y * q11EdgeS004G020082Y) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G020082Y ^ 2) = (q11EdgeS004G020082Y * q11EdgeS004G020082Y) := pow_two q11EdgeS004G020082Y
  have hBridge16 : (q11EdgeS004G020082Y ^ 2) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := hBridge15.trans hBridge14
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((422495281860418280945415544632172583127842521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (442361516633186030797418044632172583127842521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082F01U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (442361516633186030797418044632172583127842521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082F01LogArgument = N3.frac (442361516633186030797418044632172583127842521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (442361516633186030797418044632172583127842521 : Int) * 33150653393527298359355878426495338025000000 = (442361516633186030797418044632172583127842521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082F01U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082F01AtanArgument_exact : q11EdgeS004G020082F01U / q11EdgeS004G020082Y = q11EdgeS004G020082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G020082F01U = N3.frac (20554690021024843490789) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20554690021024843490789 : Int) * 1151532081941745961 * (4457155457550000000000 : Int) = (20554690021024843490789 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082F01U / q11EdgeS004G020082Y) = N3.frac (20554690021024843490789) (4457155457550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082F01AtanArgument = N3.frac (20554690021024843490789) (4457155457550000000000) := rfl
  have hInt10 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20554690021024843490789 : Int) * 4457155457550000000000 = (20554690021024843490789 : Int) * 4457155457550000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082F01U / q11EdgeS004G020082Y) = q11EdgeS004G020082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082F01LogK : Int := 4
def q11EdgeS004G020082F01LogDown : Rat := ((916991034545 : Rat) / 1099511627776)
def q11EdgeS004G020082F01LogUp : Rat := ((458495517273 : Rat) / 549755813888)
def q11EdgeS004G020082F01LogY : Rat := ((-182520593231 : Rat) / 2016502662321)
theorem q11EdgeS004G020082F01LogK_exact : logRed q11EdgeS004G020082F01LogArgument = q11EdgeS004G020082F01LogK := by
  have hBridge1 : q11EdgeS004G020082F01LogArgument = N3.frac (442361516633186030797418044632172583127842521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (699800297176190296149724573431491422059881 : Int) * 442361516633186030797418044632172583127842521 + (-9338118230262595192729327470182284639817968 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082F01LogArgument.num = (442361516633186030797418044632172583127842521 : Int) ∧ q11EdgeS004G020082F01LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (699800297176190296149724573431491422059881) (-9338118230262595192729327470182284639817968) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 442361516633186030797418044632172583127842521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (442361516633186030797418044632172583127842521 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 442361516633186030797418044632172583127842521 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33150653393527298359355878426495338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33150653393527298359355878426495338025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33150653393527298359355878426495338025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530410454296436773749694054823925408400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (442361516633186030797418044632172583127842521 : Int) * 1 * (530410454296436773749694054823925408400000000 : Int) = (442361516633186030797418044632172583127842521 : Int) * 33150653393527298359355878426495338025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082F01LogArgument / pow2z (4 : Int)) = N3.frac (442361516633186030797418044632172583127842521) (530410454296436773749694054823925408400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (530410454296436773749694054823925408400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530410454296436773749694054823925408399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (442361516633186030797418044632172583127842521 : Int) * 3 ≤ (4 : Int) * 530410454296436773749694054823925408400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794557267286189002606522085399183884216472437 rfl
  have hBridge42 : (q11EdgeS004G020082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (530410454296436773749694054823925408400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530410454296436773749694054823925408399999999 rfl
  have hInt45 : (2 : Int) * 530410454296436773749694054823925408400000000 ≤ (442361516633186030797418044632172583127842521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266263641306684544892866024248666932583527563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G020082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 442361516633186030797418044632172583127842521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G020082F01LogDown_exact : rdn (q11EdgeS004G020082F01LogArgument / pow2z q11EdgeS004G020082F01LogK) = q11EdgeS004G020082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G020082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F01LogArgument = N3.frac (442361516633186030797418044632172583127842521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (530410454296436773749694054823925408400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (442361516633186030797418044632172583127842521 : Int) * 1 * (530410454296436773749694054823925408400000000 : Int) = (442361516633186030797418044632172583127842521 : Int) * 33150653393527298359355878426495338025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F01LogArgument / pow2z q11EdgeS004G020082F01LogK) = N3.frac (442361516633186030797418044632172583127842521) (530410454296436773749694054823925408400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (530410454296436773749694054823925408400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (916991034545 : Int) * 530410454296436773749694054823925408400000000 ≤ (442361516633186030797418044632172583127842521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41474555179531341247787987625170593697463296 rfl
  have hInt18 : (442361516633186030797418044632172583127842521 : Int) * 1099511627776 < ((916991034545 : Int)+1) * 530410454296436773749694054823925408400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488935899116905432501906067198754814702536703 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082F01LogArgument / pow2z q11EdgeS004G020082F01LogK)) = N3.frac (916991034545) 1099511627776 := root129_rdn_cert (916991034545 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082F01LogDown = N3.frac (916991034545) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (916991034545 : Int) * 1099511627776 = (916991034545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082F01LogArgument / pow2z q11EdgeS004G020082F01LogK)) = q11EdgeS004G020082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082F01LogUp_exact : rup (q11EdgeS004G020082F01LogArgument / pow2z q11EdgeS004G020082F01LogK) = q11EdgeS004G020082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G020082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G020082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F01LogArgument = N3.frac (442361516633186030797418044632172583127842521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (530410454296436773749694054823925408400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (442361516633186030797418044632172583127842521 : Int) * 1 * (530410454296436773749694054823925408400000000 : Int) = (442361516633186030797418044632172583127842521 : Int) * 33150653393527298359355878426495338025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F01LogArgument / pow2z q11EdgeS004G020082F01LogK) = N3.frac (442361516633186030797418044632172583127842521) (530410454296436773749694054823925408400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (530410454296436773749694054823925408400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((916991034546 : Int)-1) * 530410454296436773749694054823925408400000000 < (442361516633186030797418044632172583127842521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41474555179531341247787987625170593697463295 rfl
  have hInt18 : (442361516633186030797418044632172583127842521 : Int) * 1099511627776 ≤ (916991034546 : Int) * 530410454296436773749694054823925408400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488935899116905432501906067198754814702536704 rfl
  have hBridge19 : (rup (q11EdgeS004G020082F01LogArgument / pow2z q11EdgeS004G020082F01LogK)) = N3.frac (916991034546) 1099511627776 := root129_rup_cert (916991034546 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082F01LogUp = N3.frac (458495517273) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (916991034546 : Int) * 549755813888 = (458495517273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082F01LogArgument / pow2z q11EdgeS004G020082F01LogK)) = q11EdgeS004G020082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082F01LogY_exact : logCoordinate q11EdgeS004G020082F01LogDown = q11EdgeS004G020082F01LogY := by
  have hBridge1 : q11EdgeS004G020082F01LogDown = N3.frac (916991034545) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((916991034545 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-182520593231 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082F01LogDown - (1 : Rat)) = N3.frac (-182520593231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((916991034545 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2016502662321 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082F01LogDown + (1 : Rat)) = N3.frac (2016502662321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182520593231 : Int) * 1099511627776 * (2016502662321 : Int) = (-182520593231 : Int) * 1099511627776 * (2016502662321 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082F01LogDown - (1 : Rat)) / (q11EdgeS004G020082F01LogDown + (1 : Rat))) = N3.frac (-182520593231) (2016502662321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082F01LogDown = ((q11EdgeS004G020082F01LogDown - (1 : Rat)) / (q11EdgeS004G020082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082F01LogDown = N3.frac (-182520593231) (2016502662321) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt23 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182520593231 : Int) * 2016502662321 = (-182520593231 : Int) * 2016502662321 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082F01LogDown = q11EdgeS004G020082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082F01LogH0 : Rat := ((61311357347253120218433637833784029209145320154512425194674426848971619344803337208209199176614940571951638469817520209684756 : Rat) / 61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055)
def q11EdgeS004G020082F01LogH1 : Rat := ((5037023026199576737285500333701833958838626897950154397373761950947103034805722275065810767241950941 : Rat) / 15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855)
def q11EdgeS004G020082F01LogH2 : Rat := ((743936280402406201614867606733191244230253599273083764570951381507398440096 : Rat) / 3697902769311641610661738059271941871261389247421328864092703340006011845655)
def q11EdgeS004G020082F01LogH3 : Rat := ((26149708894651651580606606388722296539031385962513 : Rat) / 181881230647233339895948229683668918470707641532491)
def q11EdgeS004G020082F01LogH4 : Rat := ((5003215195689450661261300 : Rat) / 44729112858624490484177451)
def q11EdgeS004G020082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082F01LogP1 : Rat := ((33313766953396163019361 : Rat) / 4066282987147680953107041)
def q11EdgeS004G020082F01LogP2 : Rat := ((1109807068625190269213935307091975224060848321 : Rat) / 16534657331566667263268020880333538042791603775681)
def q11EdgeS004G020082F01LogP3 : Rat := ((36971854047411331253091107228755459806127538918572686079434407342881 : Rat) / 67234595805666211102940691986762579477479804498569615710776424363745669921)
def q11EdgeS004G020082F01LogP4 : Rat := ((1231671729570437783627759288530642164911853769207877468948538884308182345911700326168519041 : Rat) / 273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761)
def q11EdgeS004G020082F01LogP5 : Rat := ((41031624961995945913209221539579468813148102631825615091960219529066190989068060763746266072529381096788380152801 : Rat) / 1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201)
def q11EdgeS004G020082F01LogP6 : Rat := ((1366917991703085636317677261510116503323175552681985789583734763544482466565937206662138993059869133556714547802471366646746930701380161 : Rat) / 4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241)
theorem q11EdgeS004G020082F01LogH6_exact : hsum (q11EdgeS004G020082F01LogY ^ 2) 6 0 = q11EdgeS004G020082F01LogH6 := by
  have hBridge1 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt2 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge6 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge8 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082F01LogH5_exact : hsum (q11EdgeS004G020082F01LogY ^ 2) 5 1 = q11EdgeS004G020082F01LogH5 := by
  have hBridge1 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt2 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge6 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge8 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33313766953396163019361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4066282987147680953107041 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH6)) = q11EdgeS004G020082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 5 0 q11EdgeS004G020082F01LogH6 q11EdgeS004G020082F01LogH5 q11EdgeS004G020082F01LogH6_exact hBridge32
theorem q11EdgeS004G020082F01LogH4_exact : hsum (q11EdgeS004G020082F01LogY ^ 2) 4 2 = q11EdgeS004G020082F01LogH4 := by
  have hBridge1 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt2 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge6 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge8 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F01LogH4 = N3.frac (5003215195689450661261300) (44729112858624490484177451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44729112858624490484177451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33313766953396163019361 : Int) * (1 : Int) * (44729112858624490484177451 : Int) = (33313766953396163019361 : Int) * 4066282987147680953107041 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH5) = N3.frac (33313766953396163019361) (44729112858624490484177451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44729112858624490484177451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44729112858624490484177451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44729112858624490484177451 + (33313766953396163019361 : Int) * 9) * (44729112858624490484177451 : Int) = (5003215195689450661261300 : Int) * 9 * 44729112858624490484177451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH5)) = N3.frac (5003215195689450661261300) (44729112858624490484177451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44729112858624490484177451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44729112858624490484177451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5003215195689450661261300 : Int) * 44729112858624490484177451 = (5003215195689450661261300 : Int) * 44729112858624490484177451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH5)) = q11EdgeS004G020082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 4 1 q11EdgeS004G020082F01LogH5 q11EdgeS004G020082F01LogH4 q11EdgeS004G020082F01LogH5_exact hBridge32
theorem q11EdgeS004G020082F01LogH3_exact : hsum (q11EdgeS004G020082F01LogY ^ 2) 3 3 = q11EdgeS004G020082F01LogH3 := by
  have hBridge1 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt2 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge6 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge8 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F01LogH3 = N3.frac (26149708894651651580606606388722296539031385962513) (181881230647233339895948229683668918470707641532491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F01LogH4 = N3.frac (5003215195689450661261300) (44729112858624490484177451) := rfl
  have hInt19 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44729112858624490484177451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181881230647233339895948229683668918470707641532491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33313766953396163019361 : Int) * (5003215195689450661261300 : Int) * (181881230647233339895948229683668918470707641532491 : Int) = (166675945046888738328287862483879614644580029300 : Int) * 4066282987147680953107041 * 44729112858624490484177451 := rfl
  have hBridge23 : ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH4) = N3.frac (166675945046888738328287862483879614644580029300) (181881230647233339895948229683668918470707641532491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181881230647233339895948229683668918470707641532491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181881230647233339895948229683668918470707641532491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 181881230647233339895948229683668918470707641532491 + (166675945046888738328287862483879614644580029300 : Int) * 7) * (181881230647233339895948229683668918470707641532491 : Int) = (26149708894651651580606606388722296539031385962513 : Int) * 7 * 181881230647233339895948229683668918470707641532491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH4)) = N3.frac (26149708894651651580606606388722296539031385962513) (181881230647233339895948229683668918470707641532491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181881230647233339895948229683668918470707641532491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181881230647233339895948229683668918470707641532491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26149708894651651580606606388722296539031385962513 : Int) * 181881230647233339895948229683668918470707641532491 = (26149708894651651580606606388722296539031385962513 : Int) * 181881230647233339895948229683668918470707641532491 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH4)) = q11EdgeS004G020082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 3 2 q11EdgeS004G020082F01LogH4 q11EdgeS004G020082F01LogH3 q11EdgeS004G020082F01LogH4_exact hBridge32
theorem q11EdgeS004G020082F01LogH2_exact : hsum (q11EdgeS004G020082F01LogY ^ 2) 2 4 = q11EdgeS004G020082F01LogH2 := by
  have hBridge1 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt2 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge6 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge8 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F01LogH2 = N3.frac (743936280402406201614867606733191244230253599273083764570951381507398440096) (3697902769311641610661738059271941871261389247421328864092703340006011845655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F01LogH3 = N3.frac (26149708894651651580606606388722296539031385962513) (181881230647233339895948229683668918470707641532491) := rfl
  have hInt19 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181881230647233339895948229683668918470707641532491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (739580553862328322132347611854388374252277849484265772818540668001202369131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33313766953396163019361 : Int) * (26149708894651651580606606388722296539031385962513 : Int) * (739580553862328322132347611854388374252277849484265772818540668001202369131 : Int) = (871145308015575896503998975760573995595149957763598350482142701239214193 : Int) * 4066282987147680953107041 * 181881230647233339895948229683668918470707641532491 := rfl
  have hBridge23 : ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH3) = N3.frac (871145308015575896503998975760573995595149957763598350482142701239214193) (739580553862328322132347611854388374252277849484265772818540668001202369131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (739580553862328322132347611854388374252277849484265772818540668001202369131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3697902769311641610661738059271941871261389247421328864092703340006011845655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 739580553862328322132347611854388374252277849484265772818540668001202369131 + (871145308015575896503998975760573995595149957763598350482142701239214193 : Int) * 5) * (3697902769311641610661738059271941871261389247421328864092703340006011845655 : Int) = (743936280402406201614867606733191244230253599273083764570951381507398440096 : Int) * 5 * 739580553862328322132347611854388374252277849484265772818540668001202369131 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH3)) = N3.frac (743936280402406201614867606733191244230253599273083764570951381507398440096) (3697902769311641610661738059271941871261389247421328864092703340006011845655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3697902769311641610661738059271941871261389247421328864092703340006011845655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3697902769311641610661738059271941871261389247421328864092703340006011845655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (743936280402406201614867606733191244230253599273083764570951381507398440096 : Int) * 3697902769311641610661738059271941871261389247421328864092703340006011845655 = (743936280402406201614867606733191244230253599273083764570951381507398440096 : Int) * 3697902769311641610661738059271941871261389247421328864092703340006011845655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH3)) = q11EdgeS004G020082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 2 3 q11EdgeS004G020082F01LogH3 q11EdgeS004G020082F01LogH2 q11EdgeS004G020082F01LogH3_exact hBridge32
theorem q11EdgeS004G020082F01LogH1_exact : hsum (q11EdgeS004G020082F01LogY ^ 2) 1 5 = q11EdgeS004G020082F01LogH1 := by
  have hBridge1 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt2 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge6 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge8 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F01LogH1 = N3.frac (5037023026199576737285500333701833958838626897950154397373761950947103034805722275065810767241950941) (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F01LogH2 = N3.frac (743936280402406201614867606733191244230253599273083764570951381507398440096) (3697902769311641610661738059271941871261389247421328864092703340006011845655) := rfl
  have hInt19 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3697902769311641610661738059271941871261389247421328864092703340006011845655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33313766953396163019361 : Int) * (743936280402406201614867606733191244230253599273083764570951381507398440096 : Int) * (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 : Int) = (24783319873502141304096040483579724025418467255122268374755354975980762056684180133076492846698656 : Int) * 4066282987147680953107041 * 3697902769311641610661738059271941871261389247421328864092703340006011845655 := rfl
  have hBridge23 : ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH2) = N3.frac (24783319873502141304096040483579724025418467255122268374755354975980762056684180133076492846698656) (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 + (24783319873502141304096040483579724025418467255122268374755354975980762056684180133076492846698656 : Int) * 3) * (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 : Int) = (5037023026199576737285500333701833958838626897950154397373761950947103034805722275065810767241950941 : Int) * 3 * 15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH2)) = N3.frac (5037023026199576737285500333701833958838626897950154397373761950947103034805722275065810767241950941) (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5037023026199576737285500333701833958838626897950154397373761950947103034805722275065810767241950941 : Int) * 15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 = (5037023026199576737285500333701833958838626897950154397373761950947103034805722275065810767241950941 : Int) * 15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH2)) = q11EdgeS004G020082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 1 4 q11EdgeS004G020082F01LogH2 q11EdgeS004G020082F01LogH1 q11EdgeS004G020082F01LogH2_exact hBridge32
theorem q11EdgeS004G020082F01LogH0_exact : hsum (q11EdgeS004G020082F01LogY ^ 2) 0 6 = q11EdgeS004G020082F01LogH0 := by
  have hBridge1 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt2 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge6 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge8 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082F01LogH0 = N3.frac (61311357347253120218433637833784029209145320154512425194674426848971619344803337208209199176614940571951638469817520209684756) (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082F01LogH1 = N3.frac (5037023026199576737285500333701833958838626897950154397373761950947103034805722275065810767241950941) (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855) := rfl
  have hInt19 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33313766953396163019361 : Int) * (5037023026199576737285500333701833958838626897950154397373761950947103034805722275065810767241950941 : Int) * (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 : Int) = (167802211233702994943819369672169869172736302620265351229324943258490129075323341814247983848426965972065088048210795168701 : Int) * 4066282987147680953107041 * 15036719118978223787944212879654762704439625292085096386997019787913366818247114284798202823185756855 := rfl
  have hBridge23 : ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH1) = N3.frac (167802211233702994943819369672169869172736302620265351229324943258490129075323341814247983848426965972065088048210795168701) (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 + (167802211233702994943819369672169869172736302620265351229324943258490129075323341814247983848426965972065088048210795168701 : Int) * 1) * (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 : Int) = (61311357347253120218433637833784029209145320154512425194674426848971619344803337208209199176614940571951638469817520209684756 : Int) * 1 * 61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH1)) = N3.frac (61311357347253120218433637833784029209145320154512425194674426848971619344803337208209199176614940571951638469817520209684756) (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61311357347253120218433637833784029209145320154512425194674426848971619344803337208209199176614940571951638469817520209684756 : Int) * 61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 = (61311357347253120218433637833784029209145320154512425194674426848971619344803337208209199176614940571951638469817520209684756 : Int) * 61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082F01LogY ^ 2) * q11EdgeS004G020082F01LogH1)) = q11EdgeS004G020082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 0 5 q11EdgeS004G020082F01LogH1 q11EdgeS004G020082F01LogH0 q11EdgeS004G020082F01LogH1_exact hBridge32
theorem q11EdgeS004G020082F01LogP0_exact : (q11EdgeS004G020082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082F01LogP0 := by
  have hBridge1 : q11EdgeS004G020082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082F01LogP1_exact : (q11EdgeS004G020082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082F01LogP1 := by
  have hBridge1 : q11EdgeS004G020082F01LogP1 = N3.frac (33313766953396163019361) (4066282987147680953107041) := rfl
  have hBridge2 : q11EdgeS004G020082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt4 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge8 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge10 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33313766953396163019361 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 1 * 4066282987147680953107041 := rfl
  have hBridge15 : (q11EdgeS004G020082F01LogP0 * (q11EdgeS004G020082F01LogY ^ 2)) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33313766953396163019361 : Int) * 4066282987147680953107041 = (33313766953396163019361 : Int) * 4066282987147680953107041 := rfl
  have hBridge19 : (q11EdgeS004G020082F01LogP0 * (q11EdgeS004G020082F01LogY ^ 2)) = q11EdgeS004G020082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 0 q11EdgeS004G020082F01LogP0 q11EdgeS004G020082F01LogP1 q11EdgeS004G020082F01LogP0_exact hBridge19
theorem q11EdgeS004G020082F01LogP2_exact : (q11EdgeS004G020082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082F01LogP2 := by
  have hBridge1 : q11EdgeS004G020082F01LogP2 = N3.frac (1109807068625190269213935307091975224060848321) (16534657331566667263268020880333538042791603775681) := rfl
  have hBridge2 : q11EdgeS004G020082F01LogP1 = N3.frac (33313766953396163019361) (4066282987147680953107041) := rfl
  have hBridge3 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt4 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge8 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge10 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge9.trans hBridge8
  have hInt11 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16534657331566667263268020880333538042791603775681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33313766953396163019361 : Int) * (33313766953396163019361 : Int) * (16534657331566667263268020880333538042791603775681 : Int) = (1109807068625190269213935307091975224060848321 : Int) * 4066282987147680953107041 * 4066282987147680953107041 := rfl
  have hBridge15 : (q11EdgeS004G020082F01LogP1 * (q11EdgeS004G020082F01LogY ^ 2)) = N3.frac (1109807068625190269213935307091975224060848321) (16534657331566667263268020880333538042791603775681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16534657331566667263268020880333538042791603775681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16534657331566667263268020880333538042791603775681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1109807068625190269213935307091975224060848321 : Int) * 16534657331566667263268020880333538042791603775681 = (1109807068625190269213935307091975224060848321 : Int) * 16534657331566667263268020880333538042791603775681 := rfl
  have hBridge19 : (q11EdgeS004G020082F01LogP1 * (q11EdgeS004G020082F01LogY ^ 2)) = q11EdgeS004G020082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 1 q11EdgeS004G020082F01LogP1 q11EdgeS004G020082F01LogP2 q11EdgeS004G020082F01LogP1_exact hBridge19
theorem q11EdgeS004G020082F01LogP3_exact : (q11EdgeS004G020082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082F01LogP3 := by
  have hBridge1 : q11EdgeS004G020082F01LogP3 = N3.frac (36971854047411331253091107228755459806127538918572686079434407342881) (67234595805666211102940691986762579477479804498569615710776424363745669921) := rfl
  have hBridge2 : q11EdgeS004G020082F01LogP2 = N3.frac (1109807068625190269213935307091975224060848321) (16534657331566667263268020880333538042791603775681) := rfl
  have hBridge3 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt4 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge8 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge10 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge9.trans hBridge8
  have hInt11 : (16534657331566667263268020880333538042791603775681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67234595805666211102940691986762579477479804498569615710776424363745669921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1109807068625190269213935307091975224060848321 : Int) * (33313766953396163019361 : Int) * (67234595805666211102940691986762579477479804498569615710776424363745669921 : Int) = (36971854047411331253091107228755459806127538918572686079434407342881 : Int) * 16534657331566667263268020880333538042791603775681 * 4066282987147680953107041 := rfl
  have hBridge15 : (q11EdgeS004G020082F01LogP2 * (q11EdgeS004G020082F01LogY ^ 2)) = N3.frac (36971854047411331253091107228755459806127538918572686079434407342881) (67234595805666211102940691986762579477479804498569615710776424363745669921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67234595805666211102940691986762579477479804498569615710776424363745669921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67234595805666211102940691986762579477479804498569615710776424363745669921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36971854047411331253091107228755459806127538918572686079434407342881 : Int) * 67234595805666211102940691986762579477479804498569615710776424363745669921 = (36971854047411331253091107228755459806127538918572686079434407342881 : Int) * 67234595805666211102940691986762579477479804498569615710776424363745669921 := rfl
  have hBridge19 : (q11EdgeS004G020082F01LogP2 * (q11EdgeS004G020082F01LogY ^ 2)) = q11EdgeS004G020082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 2 q11EdgeS004G020082F01LogP2 q11EdgeS004G020082F01LogP3 q11EdgeS004G020082F01LogP2_exact hBridge19
theorem q11EdgeS004G020082F01LogP4_exact : (q11EdgeS004G020082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082F01LogP4 := by
  have hBridge1 : q11EdgeS004G020082F01LogP4 = N3.frac (1231671729570437783627759288530642164911853769207877468948538884308182345911700326168519041) (273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761) := rfl
  have hBridge2 : q11EdgeS004G020082F01LogP3 = N3.frac (36971854047411331253091107228755459806127538918572686079434407342881) (67234595805666211102940691986762579477479804498569615710776424363745669921) := rfl
  have hBridge3 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt4 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge8 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge10 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge9.trans hBridge8
  have hInt11 : (67234595805666211102940691986762579477479804498569615710776424363745669921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36971854047411331253091107228755459806127538918572686079434407342881 : Int) * (33313766953396163019361 : Int) * (273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761 : Int) = (1231671729570437783627759288530642164911853769207877468948538884308182345911700326168519041 : Int) * 67234595805666211102940691986762579477479804498569615710776424363745669921 * 4066282987147680953107041 := rfl
  have hBridge15 : (q11EdgeS004G020082F01LogP3 * (q11EdgeS004G020082F01LogY ^ 2)) = N3.frac (1231671729570437783627759288530642164911853769207877468948538884308182345911700326168519041) (273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1231671729570437783627759288530642164911853769207877468948538884308182345911700326168519041 : Int) * 273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761 = (1231671729570437783627759288530642164911853769207877468948538884308182345911700326168519041 : Int) * 273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761 := rfl
  have hBridge19 : (q11EdgeS004G020082F01LogP3 * (q11EdgeS004G020082F01LogY ^ 2)) = q11EdgeS004G020082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 3 q11EdgeS004G020082F01LogP3 q11EdgeS004G020082F01LogP4 q11EdgeS004G020082F01LogP3_exact hBridge19
theorem q11EdgeS004G020082F01LogP5_exact : (q11EdgeS004G020082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082F01LogP5 := by
  have hBridge1 : q11EdgeS004G020082F01LogP5 = N3.frac (41031624961995945913209221539579468813148102631825615091960219529066190989068060763746266072529381096788380152801) (1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201) := rfl
  have hBridge2 : q11EdgeS004G020082F01LogP4 = N3.frac (1231671729570437783627759288530642164911853769207877468948538884308182345911700326168519041) (273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761) := rfl
  have hBridge3 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt4 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge8 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge10 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge9.trans hBridge8
  have hInt11 : (273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1231671729570437783627759288530642164911853769207877468948538884308182345911700326168519041 : Int) * (33313766953396163019361 : Int) * (1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201 : Int) = (41031624961995945913209221539579468813148102631825615091960219529066190989068060763746266072529381096788380152801 : Int) * 273394893072331341598985688720995685535265914401547207036309450689333942149947532450876414967013761 * 4066282987147680953107041 := rfl
  have hBridge15 : (q11EdgeS004G020082F01LogP4 * (q11EdgeS004G020082F01LogY ^ 2)) = N3.frac (41031624961995945913209221539579468813148102631825615091960219529066190989068060763746266072529381096788380152801) (1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41031624961995945913209221539579468813148102631825615091960219529066190989068060763746266072529381096788380152801 : Int) * 1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201 = (41031624961995945913209221539579468813148102631825615091960219529066190989068060763746266072529381096788380152801 : Int) * 1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201 := rfl
  have hBridge19 : (q11EdgeS004G020082F01LogP4 * (q11EdgeS004G020082F01LogY ^ 2)) = q11EdgeS004G020082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 4 q11EdgeS004G020082F01LogP4 q11EdgeS004G020082F01LogP5 q11EdgeS004G020082F01LogP4_exact hBridge19
theorem q11EdgeS004G020082F01LogP6_exact : (q11EdgeS004G020082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082F01LogP6 := by
  have hBridge1 : q11EdgeS004G020082F01LogP6 = N3.frac (1366917991703085636317677261510116503323175552681985789583734763544482466565937206662138993059869133556714547802471366646746930701380161) (4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241) := rfl
  have hBridge2 : q11EdgeS004G020082F01LogP5 = N3.frac (41031624961995945913209221539579468813148102631825615091960219529066190989068060763746266072529381096788380152801) (1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201) := rfl
  have hBridge3 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hInt4 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge8 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge10 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge9.trans hBridge8
  have hInt11 : (1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41031624961995945913209221539579468813148102631825615091960219529066190989068060763746266072529381096788380152801 : Int) * (33313766953396163019361 : Int) * (4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241 : Int) = (1366917991703085636317677261510116503323175552681985789583734763544482466565937206662138993059869133556714547802471366646746930701380161 : Int) * 1111701002473080313154360335711124715272228797307130178971729125558420531195054797570817294413936611017810425123078352991201 * 4066282987147680953107041 := rfl
  have hBridge15 : (q11EdgeS004G020082F01LogP5 * (q11EdgeS004G020082F01LogY ^ 2)) = N3.frac (1366917991703085636317677261510116503323175552681985789583734763544482466565937206662138993059869133556714547802471366646746930701380161) (4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1366917991703085636317677261510116503323175552681985789583734763544482466565937206662138993059869133556714547802471366646746930701380161 : Int) * 4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241 = (1366917991703085636317677261510116503323175552681985789583734763544482466565937206662138993059869133556714547802471366646746930701380161 : Int) * 4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241 := rfl
  have hBridge19 : (q11EdgeS004G020082F01LogP5 * (q11EdgeS004G020082F01LogY ^ 2)) = q11EdgeS004G020082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01LogY ^ 2) 5 q11EdgeS004G020082F01LogP5 q11EdgeS004G020082F01LogP6 q11EdgeS004G020082F01LogP5_exact hBridge19
def q11EdgeS004G020082F01LogPositive : QI := ⟨((2848906131069 : Rat) / 1099511627776), ((2848906131071 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082F01LogPositive_exact : logPos q11EdgeS004G020082F01LogArgument q11EdgeS004G020082F01LogK = q11EdgeS004G020082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082F01LogArgument q11EdgeS004G020082F01LogK q11EdgeS004G020082F01LogDown q11EdgeS004G020082F01LogUp q11EdgeS004G020082F01LogY q11EdgeS004G020082F01LogH0 q11EdgeS004G020082F01LogP6 q11EdgeS004G020082F01LogPositive
    q11EdgeS004G020082F01LogDown_exact q11EdgeS004G020082F01LogUp_exact q11EdgeS004G020082F01LogY_exact q11EdgeS004G020082F01LogH0_exact q11EdgeS004G020082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F01LogDown = N3.frac (916991034545) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082F01LogUp = N3.frac (458495517273) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G020082F01LogY = N3.frac (-182520593231) (2016502662321) := rfl
  have hBridge7 : q11EdgeS004G020082F01LogH0 = N3.frac (61311357347253120218433637833784029209145320154512425194674426848971619344803337208209199176614940571951638469817520209684756) (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055) := rfl
  have hBridge8 : q11EdgeS004G020082F01LogP6 = N3.frac (1366917991703085636317677261510116503323175552681985789583734763544482466565937206662138993059869133556714547802471366646746930701380161) (4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (916991034545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916991034544 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2016502662321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2016502662320 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182520593231 : Int) * 1 < (0 : Int) * 2016502662321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182520593230 rfl
  have hBridge16 : q11EdgeS004G020082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G020082F01LogY) = N3.frac (182520593231) (2016502662321) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182520593231) (2016502662321))
  have hInt18 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182520593231 : Int) * (61311357347253120218433637833784029209145320154512425194674426848971619344803337208209199176614940571951638469817520209684756 : Int) * (123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655 : Int) = (-11190585314818469970584267879027666784786635605089028428092487050379214005096220644270878396867195695650423492953534876988993176617486636 : Int) * 2016502662321 * 61143555136019417223489818464111859339972583851892159843445101905713129215728013866394951192766513605979573381769309414516055 := rfl
  have hBridge22 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogH0) = N3.frac (-11190585314818469970584267879027666784786635605089028428092487050379214005096220644270878396867195695650423492953534876988993176617486636) (123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11190585314818469970584267879027666784786635605089028428092487050379214005096220644270878396867195695650423492953534876988993176617486636 : Int) * (123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655 : Int) = (-22381170629636939941168535758055333569573271210178056856184974100758428010192441288541756793734391391300846985907069753977986353234973272 : Int) * 1 * 123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogH0)) = N3.frac (-22381170629636939941168535758055333569573271210178056856184974100758428010192441288541756793734391391300846985907069753977986353234973272) (123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9115581880707395421720589656575487376272226615455825705125025575047246115100641663952634732013736610126492724049378087213952605919082512692227310055917804485361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182520593231 : Int) * (1366917991703085636317677261510116503323175552681985789583734763544482466565937206662138993059869133556714547802471366646746930701380161 : Int) * (9115581880707395421720589656575487376272226615455825705125025575047246115100641663952634732013736610126492724049378087213952605919082512692227310055917804485361 : Int) = (249490682743774326353897572142825987094469384786272339401935209590696452054492982337468654400664306155997508248234981248255557007944353896174290191 : Int) * 2016502662321 * 4520490873151308466479485182467650336630257747409565764414822758448750319397591160445494105432890820692868874877273620171569986176397394277084146241 := rfl
  have hBridge32 : ((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) = N3.frac (249490682743774326353897572142825987094469384786272339401935209590696452054492982337468654400664306155997508248234981248255557007944353896174290191) (9115581880707395421720589656575487376272226615455825705125025575047246115100641663952634732013736610126492724049378087213952605919082512692227310055917804485361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2016502662321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182520593231 : Int) * (-182520593231 : Int) * (4066282987147680953107041 : Int) = (33313766953396163019361 : Int) * 2016502662321 * 2016502662321 := rfl
  have hBridge37 : (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) = N3.frac (33313766953396163019361) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G020082F01LogY ^ 2) = (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogY) := pow_two q11EdgeS004G020082F01LogY
  have hBridge39 : (q11EdgeS004G020082F01LogY ^ 2) = N3.frac (33313766953396163019361) (4066282987147680953107041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4066282987147680953107041 - (33313766953396163019361 : Int) * 1) * (4066282987147680953107041 : Int) = (4032969220194284790087680 : Int) * 1 * 4066282987147680953107041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2)) = N3.frac (4032969220194284790087680) (4066282987147680953107041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9115581880707395421720589656575487376272226615455825705125025575047246115100641663952634732013736610126492724049378087213952605919082512692227310055917804485361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4066282987147680953107041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9040900809228034090568654951102997729825543931238170800461051014201290277678476852967005157475792472617761333518820790240935235460010794062739786919958575841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4032969220194284790087680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (249490682743774326353897572142825987094469384786272339401935209590696452054492982337468654400664306155997508248234981248255557007944353896174290191 : Int) * 4066282987147680953107041 * (9040900809228034090568654951102997729825543931238170800461051014201290277678476852967005157475792472617761333518820790240935235460010794062739786919958575841280 : Int) = (249490682743774326353897572142825987094469384786272339401935209590696452054492982337468654400664306155997508248234981248255557007944353896174290191 : Int) * 9115581880707395421720589656575487376272226615455825705125025575047246115100641663952634732013736610126492724049378087213952605919082512692227310055917804485361 * (4032969220194284790087680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) / ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2))) = N3.frac (249490682743774326353897572142825987094469384786272339401935209590696452054492982337468654400664306155997508248234981248255557007944353896174290191) (9040900809228034090568654951102997729825543931238170800461051014201290277678476852967005157475792472617761333518820790240935235460010794062739786919958575841280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9040900809228034090568654951102997729825543931238170800461051014201290277678476852967005157475792472617761333518820790240935235460010794062739786919958575841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4520450404614017045284327475551498864912771965619085400230525507100645138839238426483502578737896236308880666759410395120467617730005397031369893459979287920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (249490682743774326353897572142825987094469384786272339401935209590696452054492982337468654400664306155997508248234981248255557007944353896174290191 : Int) * (4520450404614017045284327475551498864912771965619085400230525507100645138839238426483502578737896236308880666759410395120467617730005397031369893459979287920640 : Int) = (249490682743774326353897572142825987094469384786272339401935209590696452054492982337468654400664306155997508248234981248255557007944353896174290191 : Int) * 1 * 9040900809228034090568654951102997729825543931238170800461051014201290277678476852967005157475792472617761333518820790240935235460010794062739786919958575841280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) / ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2)))) = N3.frac (249490682743774326353897572142825987094469384786272339401935209590696452054492982337468654400664306155997508248234981248255557007944353896174290191) (4520450404614017045284327475551498864912771965619085400230525507100645138839238426483502578737896236308880666759410395120467617730005397031369893459979287920640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G020082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G020082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G020082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G020082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((458495517273 : Int) * 1099511627776 - (916991034545 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G020082F01LogUp - q11EdgeS004G020082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (916991034545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (916991034545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (916991034545 : Int) = (1 : Int) * 1099511627776 * (916991034545 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G020082F01LogUp - q11EdgeS004G020082F01LogDown) / q11EdgeS004G020082F01LogDown) = N3.frac (1) (916991034545) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4520450404614017045284327475551498864912771965619085400230525507100645138839238426483502578737896236308880666759410395120467617730005397031369893459979287920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (49724954450754187498127602231066487514040491621809939402535780578107096527231622691318528366116858599397687334353514346325143795030059367345068828059772167127040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22381170629636939941168535758055333569573271210178056856184974100758428010192441288541756793734391391300846985907069753977986353234973272 : Int) * 4520450404614017045284327475551498864912771965619085400230525507100645138839238426483502578737896236308880666759410395120467617730005397031369893459979287920640 - (249490682743774326353897572142825987094469384786272339401935209590696452054492982337468654400664306155997508248234981248255557007944353896174290191 : Int) * 123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655) * (49724954450754187498127602231066487514040491621809939402535780578107096527231622691318528366116858599397687334353514346325143795030059367345068828059772167127040 : Int) = (-9026257226126956357051869241412456429426037069015143068679313119081050161321852715891689334517914876561446551068147014476184363850529936405947416518635450840997 : Int) * 123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655 * 4520450404614017045284327475551498864912771965619085400230525507100645138839238426483502578737896236308880666759410395120467617730005397031369893459979287920640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) / ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2))))) = N3.frac (-9026257226126956357051869241412456429426037069015143068679313119081050161321852715891689334517914876561446551068147014476184363850529936405947416518635450840997) (49724954450754187498127602231066487514040491621809939402535780578107096527231622691318528366116858599397687334353514346325143795030059367345068828059772167127040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G020082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (49724954450754187498127602231066487514040491621809939402535780578107096527231622691318528366116858599397687334353514346325143795030059367345068828059772167127040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4742141194415491819203148100954674483684586679631227436307504709063253071520960110790112339603124484958428128657676157600893382552152573332316286855675904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9026257226126956357051869241412456429426037069015143068679313119081050161321852715891689334517914876561446551068147014476184363850529936405947416518635450840997 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 49724954450754187498127602231066487514040491621809939402535780578107096527231622691318528366116858599397687334353514346325143795030059367345068828059772167127040) * (4742141194415491819203148100954674483684586679631227436307504709063253071520960110790112339603124484958428128657676157600893382552152573332316286855675904000000000000000000000 : Int) = (12287196225921718541690528970306329133960224833361118484004934517426436968128100050904359138264381795944706300270688676030949103535206726379949916919628493161559267288084048747 : Int) * 49724954450754187498127602231066487514040491621809939402535780578107096527231622691318528366116858599397687334353514346325143795030059367345068828059772167127040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) / ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2))))) + ((q11EdgeS004G020082F01LogK : Rat) * L2.lo)) = N3.frac (12287196225921718541690528970306329133960224833361118484004934517426436968128100050904359138264381795944706300270688676030949103535206726379949916919628493161559267288084048747) (4742141194415491819203148100954674483684586679631227436307504709063253071520960110790112339603124484958428128657676157600893382552152573332316286855675904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4520450404614017045284327475551498864912771965619085400230525507100645138839238426483502578737896236308880666759410395120467617730005397031369893459979287920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3314996963383612499875173482071099167602699441453995960169052038540473101815441512754568557741123906626512488956900956421676253002003957823004588537318144475136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22381170629636939941168535758055333569573271210178056856184974100758428010192441288541756793734391391300846985907069753977986353234973272 : Int) * 4520450404614017045284327475551498864912771965619085400230525507100645138839238426483502578737896236308880666759410395120467617730005397031369893459979287920640 + (249490682743774326353897572142825987094469384786272339401935209590696452054492982337468654400664306155997508248234981248255557007944353896174290191 : Int) * 123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655) * (3314996963383612499875173482071099167602699441453995960169052038540473101815441512754568557741123906626512488956900956421676253002003957823004588537318144475136 : Int) = (-601750481741431170802100413748844712189259659819937649480934341840947172447390492929766032593766037744308795755514337952981546284204554276784842715527974430453 : Int) * 123296141715554008113518100791518547551804185192489953477693934553477675783599426707807023874686529163795079709481597759821234671298063655 * 4520450404614017045284327475551498864912771965619085400230525507100645138839238426483502578737896236308880666759410395120467617730005397031369893459979287920640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) / ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2))))) = N3.frac (-601750481741431170802100413748844712189259659819937649480934341840947172447390492929766032593766037744308795755514337952981546284204554276784842715527974430453) (3314996963383612499875173482071099167602699441453995960169052038540473101815441512754568557741123906626512488956900956421676253002003957823004588537318144475136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3314996963383612499875173482071099167602699441453995960169052038540473101815441512754568557741123906626512488956900956421676253002003957823004588537318144475136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (916991034545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16574984816918062499375867410355495838013497207269979800845260192702365509077207563772842788705619533132562444784504782108381265010019789115022942686590722375680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-601750481741431170802100413748844712189259659819937649480934341840947172447390492929766032593766037744308795755514337952981546284204554276784842715527974430453 : Int) * 916991034545 + (1 : Int) * 3314996963383612499875173482071099167602699441453995960169052038540473101815441512754568557741123906626512488956900956421676253002003957823004588537318144475136) * (16574984816918062499375867410355495838013497207269979800845260192702365509077207563772842788705619533132562444784504782108381265010019789115022942686590722375680 : Int) = (-3008752408689080448480346180125752174547455286801877650158457844586231092891936964512496485370984680781844954734555153202631493989820328607363010607481750274761 : Int) * 3314996963383612499875173482071099167602699441453995960169052038540473101815441512754568557741123906626512488956900956421676253002003957823004588537318144475136 * 916991034545 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) / ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2))))) + ((q11EdgeS004G020082F01LogUp - q11EdgeS004G020082F01LogDown) / q11EdgeS004G020082F01LogDown)) = N3.frac (-3008752408689080448480346180125752174547455286801877650158457844586231092891936964512496485370984680781844954734555153202631493989820328607363010607481750274761) (16574984816918062499375867410355495838013497207269979800845260192702365509077207563772842788705619533132562444784504782108381265010019789115022942686590722375680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G020082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16574984816918062499375867410355495838013497207269979800845260192702365509077207563772842788705619533132562444784504782108381265010019789115022942686590722375680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1580713731471830606401049366984891494561528893210409145435834903021084357173653370263370779867708161652809376219225385866964460850717524444105428951891968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3008752408689080448480346180125752174547455286801877650158457844586231092891936964512496485370984680781844954734555153202631493989820328607363010607481750274761 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 16574984816918062499375867410355495838013497207269979800845260192702365509077207563772842788705619533132562444784504782108381265010019789115022942686590722375680) * (1580713731471830606401049366984891494561528893210409145435834903021084357173653370263370779867708161652809376219225385866964460850717524444105428951891968000000000000000000000 : Int) = (4095732075309137802999070853376945191557914376773785204032252111983586385827862146200737035820039475301944393649270549801005220511875543313820603711302252004618516854316052871 : Int) * 16574984816918062499375867410355495838013497207269979800845260192702365509077207563772842788705619533132562444784504782108381265010019789115022942686590722375680 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) / ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2))))) + ((q11EdgeS004G020082F01LogUp - q11EdgeS004G020082F01LogDown) / q11EdgeS004G020082F01LogDown)) + ((q11EdgeS004G020082F01LogK : Rat) * L2.hi)) = N3.frac (4095732075309137802999070853376945191557914376773785204032252111983586385827862146200737035820039475301944393649270549801005220511875543313820603711302252004618516854316052871) (1580713731471830606401049366984891494561528893210409145435834903021084357173653370263370779867708161652809376219225385866964460850717524444105428951891968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4742141194415491819203148100954674483684586679631227436307504709063253071520960110790112339603124484958428128657676157600893382552152573332316286855675904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2848906131069 : Int) * 4742141194415491819203148100954674483684586679631227436307504709063253071520960110790112339603124484958428128657676157600893382552152573332316286855675904000000000000000000000 ≤ (12287196225921718541690528970306329133960224833361118484004934517426436968128100050904359138264381795944706300270688676030949103535206726379949916919628493161559267288084048747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1147252202613332148200806791668166591248590329850110804939981976380302084703830888557872514607534583025589124232100277585567036721475387437069433647053150219161566114503196672 rfl
  have hInt115 : (12287196225921718541690528970306329133960224833361118484004934517426436968128100050904359138264381795944706300270688676030949103535206726379949916919628493161559267288084048747 : Int) * 1099511627776 < ((2848906131069 : Int)+1) * 4742141194415491819203148100954674483684586679631227436307504709063253071520960110790112339603124484958428128657676157600893382552152573332316286855675904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3594888991802159671002341309286507892435996349781116631367522732682950986817129222232239824995589901932839004425575880015326345830677185895246853208622753780838433885496803327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) / ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2))))) + ((q11EdgeS004G020082F01LogK : Rat) * L2.lo))) = N3.frac (2848906131069) 1099511627776 := root129_rdn_cert (2848906131069 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1580713731471830606401049366984891494561528893210409145435834903021084357173653370263370779867708161652809376219225385866964460850717524444105428951891968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2848906131071 : Int)-1) * 1580713731471830606401049366984891494561528893210409145435834903021084357173653370263370779867708161652809376219225385866964460850717524444105428951891968000000000000000000000 < (4095732075309137802999070853376945191557914376773785204032252111983586385827862146200737035820039475301944393649270549801005220511875543313820603711302252004618516854316052871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 888894610179279727042615165143344562091227035136435949220812644214662489019436895619717247650532758213320844140142998679959170198735121743654158844418776399934343360488144895 rfl
  have hInt119 : (4095732075309137802999070853376945191557914376773785204032252111983586385827862146200737035820039475301944393649270549801005220511875543313820603711302252004618516854316052871 : Int) * 1099511627776 ≤ (2848906131071 : Int) * 1580713731471830606401049366984891494561528893210409145435834903021084357173653370263370779867708161652809376219225385866964460850717524444105428951891968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 691819121292550879358434201841546932470301858073973196215022258806421868154216474643653532217175403439488532079082387187005290651982402700451270107473191600065656639511855104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) / ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2))))) + ((q11EdgeS004G020082F01LogUp - q11EdgeS004G020082F01LogDown) / q11EdgeS004G020082F01LogDown)) + ((q11EdgeS004G020082F01LogK : Rat) * L2.hi))) = N3.frac (2848906131071) 1099511627776 := root129_rup_cert (2848906131071 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G020082F01LogPositive.lo = N3.frac (2848906131069) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G020082F01LogPositive.hi = N3.frac (2848906131071) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2848906131069 : Int) * 1099511627776 = (2848906131069 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) / ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2))))) + ((q11EdgeS004G020082F01LogK : Rat) * L2.lo))) = q11EdgeS004G020082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2848906131071 : Int) * 1099511627776 = (2848906131071 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G020082F01LogY * q11EdgeS004G020082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082F01LogY) * q11EdgeS004G020082F01LogP6) / ((1 : Rat) - (q11EdgeS004G020082F01LogY ^ 2))))) + ((q11EdgeS004G020082F01LogUp - q11EdgeS004G020082F01LogDown) / q11EdgeS004G020082F01LogDown)) + ((q11EdgeS004G020082F01LogK : Rat) * L2.hi))) = q11EdgeS004G020082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G020082F01LogValue : QI := ⟨((2848906131069 : Rat) / 1099511627776), ((2848906131071 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082F01LogValue_exact : logI q11EdgeS004G020082F01LogArgument = q11EdgeS004G020082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082F01LogArgument q11EdgeS004G020082F01LogK q11EdgeS004G020082F01LogPositive q11EdgeS004G020082F01LogValue q11EdgeS004G020082F01LogK_exact q11EdgeS004G020082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F01LogArgument = N3.frac (442361516633186030797418044632172583127842521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (442361516633186030797418044632172583127842521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 442361516633186030797418044632172583127842520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082F01LogPositive.lo = N3.frac (2848906131069) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G020082F01LogPositive.hi = N3.frac (2848906131071) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G020082F01LogValue.lo = N3.frac (2848906131069) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G020082F01LogValue.hi = N3.frac (2848906131071) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2848906131069 : Int) * 1099511627776 = (2848906131069 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G020082F01LogPositive.lo = q11EdgeS004G020082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2848906131071 : Int) * 1099511627776 = (2848906131071 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G020082F01LogPositive.hi = q11EdgeS004G020082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082F01AtanMagnitude : Rat := ((20554690021024843490789 : Rat) / 4457155457550000000000)
def q11EdgeS004G020082F01AtanReduced : Rat := ((4457155457550000000000 : Rat) / 20554690021024843490789)
def q11EdgeS004G020082F01AtanRatio : Rat := ((-2726068190824843490789 : Rat) / 86675915541649373963156)
def q11EdgeS004G020082F01AtanDown : Rat := ((-34581044287 : Rat) / 1099511627776)
def q11EdgeS004G020082F01AtanUp : Rat := ((-17290522143 : Rat) / 549755813888)
def q11EdgeS004G020082F01AtanIndex : Nat := 1
theorem q11EdgeS004G020082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082F01AtanArgument = q11EdgeS004G020082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082F01AtanArgument = N3.frac (20554690021024843490789) (4457155457550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (0 : Int) * 4457155457550000000000 ≤ (20554690021024843490789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20554690021024843490789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082F01AtanMagnitude = N3.frac (20554690021024843490789) (4457155457550000000000) := rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20554690021024843490789 : Int) * 4457155457550000000000 = (20554690021024843490789 : Int) * 4457155457550000000000 := rfl
  have hBridge11 : q11EdgeS004G020082F01AtanArgument = q11EdgeS004G020082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082F01AtanMagnitude = q11EdgeS004G020082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G020082F01AtanMagnitude = N3.frac (20554690021024843490789) (4457155457550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (1 : Int) * 4457155457550000000000 < (20554690021024843490789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16097534563474843490788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20554690021024843490789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20554690021024843490789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4457155457550000000000 * (20554690021024843490789 : Int) = (4457155457550000000000 : Int) * 1 * (20554690021024843490789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082F01AtanMagnitude) = N3.frac (4457155457550000000000) (20554690021024843490789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082F01AtanReduced = N3.frac (4457155457550000000000) (20554690021024843490789) := rfl
  have hInt14 : (20554690021024843490789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20554690021024843490789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4457155457550000000000 : Int) * 20554690021024843490789 = (4457155457550000000000 : Int) * 20554690021024843490789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082F01AtanMagnitude) = q11EdgeS004G020082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082F01AtanIndex_exact : atIdx q11EdgeS004G020082F01AtanReduced = q11EdgeS004G020082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G020082F01AtanReduced = N3.frac (4457155457550000000000) (20554690021024843490789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (20554690021024843490789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20554690021024843490788 rfl
  have hInt12 : (1 : Int) * 20554690021024843490789 ≤ (4457155457550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15102553639375156509211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (20554690021024843490789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20554690021024843490788 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4457155457550000000000 : Int) * 8 < (3 : Int) * 20554690021024843490789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26006826402674530472366 rfl
  have hBridge25 : q11EdgeS004G020082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G020082F01AtanIndex]
theorem q11EdgeS004G020082F01AtanRatio_exact : (q11EdgeS004G020082F01AtanReduced - (q11EdgeS004G020082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082F01AtanReduced * ((q11EdgeS004G020082F01AtanIndex : Rat) / 4)) = q11EdgeS004G020082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G020082F01AtanReduced = N3.frac (4457155457550000000000) (20554690021024843490789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G020082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G020082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G020082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20554690021024843490789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82218760084099373963156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4457155457550000000000 : Int) * 4 - (1 : Int) * 20554690021024843490789) * (82218760084099373963156 : Int) = (-2726068190824843490789 : Int) * 20554690021024843490789 * 4 := rfl
  have hBridge16 : (q11EdgeS004G020082F01AtanReduced - ((q11EdgeS004G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2726068190824843490789) (82218760084099373963156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20554690021024843490789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20554690021024843490789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4457155457550000000000 : Int) * (1 : Int) * (20554690021024843490789 : Int) = (1114288864387500000000 : Int) * 20554690021024843490789 * 4 := rfl
  have hBridge22 : (q11EdgeS004G020082F01AtanReduced * ((q11EdgeS004G020082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114288864387500000000) (20554690021024843490789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20554690021024843490789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20554690021024843490789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20554690021024843490789 + (1114288864387500000000 : Int) * 1) * (20554690021024843490789 : Int) = (21668978885412343490789 : Int) * 1 * 20554690021024843490789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082F01AtanReduced * ((q11EdgeS004G020082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (21668978885412343490789) (20554690021024843490789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (82218760084099373963156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20554690021024843490789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86675915541649373963156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21668978885412343490789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2726068190824843490789 : Int) * 20554690021024843490789 * (86675915541649373963156 : Int) = (-2726068190824843490789 : Int) * 82218760084099373963156 * (21668978885412343490789 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082F01AtanReduced - ((q11EdgeS004G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082F01AtanReduced * ((q11EdgeS004G020082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2726068190824843490789) (86675915541649373963156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082F01AtanRatio = N3.frac (-2726068190824843490789) (86675915541649373963156) := rfl
  have hInt35 : (86675915541649373963156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (86675915541649373963156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2726068190824843490789 : Int) * 86675915541649373963156 = (-2726068190824843490789 : Int) * 86675915541649373963156 := rfl
  have hBridge38 : ((q11EdgeS004G020082F01AtanReduced - ((q11EdgeS004G020082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082F01AtanReduced * ((q11EdgeS004G020082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082F01AtanDown_exact : rdn q11EdgeS004G020082F01AtanRatio = q11EdgeS004G020082F01AtanDown := by
  have hBridge1 : q11EdgeS004G020082F01AtanRatio = N3.frac (-2726068190824843490789) (86675915541649373963156) := rfl
  have hInt2 : 0 < (86675915541649373963156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-34581044287 : Int) * 86675915541649373963156 ≤ (-2726068190824843490789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39849539387870889734508 rfl
  have hInt4 : (-2726068190824843490789 : Int) * 1099511627776 < ((-34581044287 : Int)+1) * 86675915541649373963156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46826376153778484228647 rfl
  have hBridge5 : (rdn q11EdgeS004G020082F01AtanRatio) = N3.frac (-34581044287) 1099511627776 := root129_rdn_cert (-34581044287 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34581044287 : Int) * 1099511627776 = (-34581044287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082F01AtanRatio) = q11EdgeS004G020082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082F01AtanUp_exact : rup q11EdgeS004G020082F01AtanRatio = q11EdgeS004G020082F01AtanUp := by
  have hBridge1 : q11EdgeS004G020082F01AtanRatio = N3.frac (-2726068190824843490789) (86675915541649373963156) := rfl
  have hInt2 : 0 < (86675915541649373963156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-34581044286 : Int)-1) * 86675915541649373963156 < (-2726068190824843490789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39849539387870889734507 rfl
  have hInt4 : (-2726068190824843490789 : Int) * 1099511627776 ≤ (-34581044286 : Int) * 86675915541649373963156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46826376153778484228648 rfl
  have hBridge5 : (rup q11EdgeS004G020082F01AtanRatio) = N3.frac (-34581044286) 1099511627776 := root129_rup_cert (-34581044286 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082F01AtanUp = N3.frac (-17290522143) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34581044286 : Int) * 549755813888 = (-17290522143 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082F01AtanRatio) = q11EdgeS004G020082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082F01AtanH0 : Rat := ((8944547341011522133067147912666584518133270675983736992576584408438520940914015941341949678506107623853822634603470718380613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G020082F01AtanH1 : Rat := ((2465601833285870006565019717771533345730851833529854085417694779523180590191603500576394007663815483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G020082F01AtanH2 : Rat := ((1223560552264578462868782052138595645602518199271931930294079414809570099013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G020082F01AtanH3 : Rat := ((144577433883760358741896504457256966106543164150079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G020082F01AtanH4 : Rat := ((13287421378145105823722615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G020082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082F01AtanP1 : Rat := ((1195848623979455338369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G020082F01AtanP2 : Rat := ((1430053931473556765316468191633532283580161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G020082F01AtanP3 : Rat := ((1710128026169063176053383926537230177949827939628994854990497409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G020082F01AtanP4 : Rat := ((2045054246922976188809175602940984838309335327112147435529118264655795535011712785921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G020082F01AtanP5 : Rat := ((2445575307146182361852144774632792590506598195316684864058591019269170801973965332976898169895496714302849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G020082F01AtanP6 : Rat := ((2924537865888896027095510207315742407788255438741778836130436586351052403312042412227625475620313350755136965303751689235713281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G020082F01AtanH6_exact : hsum (-q11EdgeS004G020082F01AtanDown ^ 2) 6 0 = q11EdgeS004G020082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge8 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (-1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082F01AtanH5_exact : hsum (-q11EdgeS004G020082F01AtanDown ^ 2) 5 1 = q11EdgeS004G020082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge8 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (-1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1195848623979455338369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH6)) = q11EdgeS004G020082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F01AtanDown ^ 2) 5 0 q11EdgeS004G020082F01AtanH6 q11EdgeS004G020082F01AtanH5 q11EdgeS004G020082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a32cf444fa7ec026 : q11EdgeS004G020082F01AtanH4 = N3.frac (13287421378145105823722615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanH4_exact : hsum (-q11EdgeS004G020082F01AtanDown ^ 2) 4 2 = q11EdgeS004G020082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge8 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (-1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F01AtanH4 = N3.frac (13287421378145105823722615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a32cf444fa7ec026
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1195848623979455338369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1195848623979455338369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH5) = N3.frac (-1195848623979455338369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1195848623979455338369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287421378145105823722615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH5)) = N3.frac (13287421378145105823722615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287421378145105823722615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287421378145105823722615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH5)) = q11EdgeS004G020082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F01AtanDown ^ 2) 4 1 q11EdgeS004G020082F01AtanH5 q11EdgeS004G020082F01AtanH4 q11EdgeS004G020082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c2ba8c7d9e377dfc : q11EdgeS004G020082F01AtanH3 = N3.frac (144577433883760358741896504457256966106543164150079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanH3_exact : hsum (-q11EdgeS004G020082F01AtanDown ^ 2) 3 3 = q11EdgeS004G020082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge8 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (-1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F01AtanH3 = N3.frac (144577433883760358741896504457256966106543164150079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2ba8c7d9e377dfc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F01AtanH4 = N3.frac (13287421378145105823722615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a32cf444fa7ec026
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1195848623979455338369 : Int) * (13287421378145105823722615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15889744571290022895470568807864691342022514935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH4) = N3.frac (-15889744571290022895470568807864691342022514935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15889744571290022895470568807864691342022514935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144577433883760358741896504457256966106543164150079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH4)) = N3.frac (144577433883760358741896504457256966106543164150079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144577433883760358741896504457256966106543164150079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144577433883760358741896504457256966106543164150079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH4)) = q11EdgeS004G020082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F01AtanDown ^ 2) 3 2 q11EdgeS004G020082F01AtanH4 q11EdgeS004G020082F01AtanH3 q11EdgeS004G020082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_69c27dd2c312cb1f : q11EdgeS004G020082F01AtanH2 = N3.frac (1223560552264578462868782052138595645602518199271931930294079414809570099013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanH2_exact : hsum (-q11EdgeS004G020082F01AtanDown ^ 2) 2 4 = q11EdgeS004G020082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge8 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (-1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F01AtanH2 = N3.frac (1223560552264578462868782052138595645602518199271931930294079414809570099013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69c27dd2c312cb1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F01AtanH3 = N3.frac (144577433883760358741896504457256966106543164150079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2ba8c7d9e377dfc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1195848623979455338369 : Int) * (144577433883760358741896504457256966106543164150079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-172892725368375506488623175249377173185628252574401536838736537243081151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH3) = N3.frac (-172892725368375506488623175249377173185628252574401536838736537243081151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-172892725368375506488623175249377173185628252574401536838736537243081151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223560552264578462868782052138595645602518199271931930294079414809570099013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH3)) = N3.frac (1223560552264578462868782052138595645602518199271931930294079414809570099013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223560552264578462868782052138595645602518199271931930294079414809570099013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223560552264578462868782052138595645602518199271931930294079414809570099013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH3)) = q11EdgeS004G020082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F01AtanDown ^ 2) 2 3 q11EdgeS004G020082F01AtanH3 q11EdgeS004G020082F01AtanH2 q11EdgeS004G020082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a7efb4a3a8ebdcb4 : q11EdgeS004G020082F01AtanH1 = N3.frac (2465601833285870006565019717771533345730851833529854085417694779523180590191603500576394007663815483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanH1_exact : hsum (-q11EdgeS004G020082F01AtanDown ^ 2) 1 5 = q11EdgeS004G020082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge8 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (-1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F01AtanH1 = N3.frac (2465601833285870006565019717771533345730851833529854085417694779523180590191603500576394007663815483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a7efb4a3a8ebdcb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F01AtanH2 = N3.frac (1223560552264578462868782052138595645602518199271931930294079414809570099013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69c27dd2c312cb1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1195848623979455338369 : Int) * (1223560552264578462868782052138595645602518199271931930294079414809570099013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1463193202781138601230352854299346635271889792079863871138277511483193085036334700127202747929797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH2) = N3.frac (-1463193202781138601230352854299346635271889792079863871138277511483193085036334700127202747929797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1463193202781138601230352854299346635271889792079863871138277511483193085036334700127202747929797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465601833285870006565019717771533345730851833529854085417694779523180590191603500576394007663815483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH2)) = N3.frac (2465601833285870006565019717771533345730851833529854085417694779523180590191603500576394007663815483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465601833285870006565019717771533345730851833529854085417694779523180590191603500576394007663815483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465601833285870006565019717771533345730851833529854085417694779523180590191603500576394007663815483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH2)) = q11EdgeS004G020082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F01AtanDown ^ 2) 1 4 q11EdgeS004G020082F01AtanH2 q11EdgeS004G020082F01AtanH1 q11EdgeS004G020082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_67a3b5ddda7495b3 : q11EdgeS004G020082F01AtanH0 = N3.frac (8944547341011522133067147912666584518133270675983736992576584408438520940914015941341949678506107623853822634603470718380613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanH0_exact : hsum (-q11EdgeS004G020082F01AtanDown ^ 2) 0 6 = q11EdgeS004G020082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge8 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (-1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082F01AtanH0 = N3.frac (8944547341011522133067147912666584518133270675983736992576584408438520940914015941341949678506107623853822634603470718380613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_67a3b5ddda7495b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082F01AtanH1 = N3.frac (2465601833285870006565019717771533345730851833529854085417694779523180590191603500576394007663815483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a7efb4a3a8ebdcb4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1195848623979455338369 : Int) * (2465601833285870006565019717771533345730851833529854085417694779523180590191603500576394007663815483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2948486559616130090612018323851626419159896169522479381650261974823069374338798049771470609569962071581856282099346167227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH1) = N3.frac (-2948486559616130090612018323851626419159896169522479381650261974823069374338798049771470609569962071581856282099346167227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2948486559616130090612018323851626419159896169522479381650261974823069374338798049771470609569962071581856282099346167227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944547341011522133067147912666584518133270675983736992576584408438520940914015941341949678506107623853822634603470718380613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH1)) = N3.frac (8944547341011522133067147912666584518133270675983736992576584408438520940914015941341949678506107623853822634603470718380613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944547341011522133067147912666584518133270675983736992576584408438520940914015941341949678506107623853822634603470718380613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944547341011522133067147912666584518133270675983736992576584408438520940914015941341949678506107623853822634603470718380613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082F01AtanDown ^ 2)) * q11EdgeS004G020082F01AtanH1)) = q11EdgeS004G020082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082F01AtanDown ^ 2) 0 5 q11EdgeS004G020082F01AtanH1 q11EdgeS004G020082F01AtanH0 q11EdgeS004G020082F01AtanH1_exact hBridge33
theorem q11EdgeS004G020082F01AtanP0_exact : (q11EdgeS004G020082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G020082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8f25760ef4bb70ce : q11EdgeS004G020082F01AtanP1 = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanP1_exact : (q11EdgeS004G020082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G020082F01AtanP1 = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f25760ef4bb70ce
  have hBridge2 : q11EdgeS004G020082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge10 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1195848623979455338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F01AtanP0 * (q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1195848623979455338369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1195848623979455338369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F01AtanP0 * (q11EdgeS004G020082F01AtanDown ^ 2)) = q11EdgeS004G020082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01AtanDown ^ 2) 0 q11EdgeS004G020082F01AtanP0 q11EdgeS004G020082F01AtanP1 q11EdgeS004G020082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_60957ab81d679938 : q11EdgeS004G020082F01AtanP2 = N3.frac (1430053931473556765316468191633532283580161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanP2_exact : (q11EdgeS004G020082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G020082F01AtanP2 = N3.frac (1430053931473556765316468191633532283580161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60957ab81d679938
  have hBridge2 : q11EdgeS004G020082F01AtanP1 = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f25760ef4bb70ce
  have hBridge3 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge10 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1195848623979455338369 : Int) * (1195848623979455338369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1430053931473556765316468191633532283580161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F01AtanP1 * (q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (1430053931473556765316468191633532283580161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1430053931473556765316468191633532283580161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1430053931473556765316468191633532283580161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F01AtanP1 * (q11EdgeS004G020082F01AtanDown ^ 2)) = q11EdgeS004G020082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01AtanDown ^ 2) 1 q11EdgeS004G020082F01AtanP1 q11EdgeS004G020082F01AtanP2 q11EdgeS004G020082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f043a2c907fa47a4 : q11EdgeS004G020082F01AtanP3 = N3.frac (1710128026169063176053383926537230177949827939628994854990497409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanP3_exact : (q11EdgeS004G020082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G020082F01AtanP3 = N3.frac (1710128026169063176053383926537230177949827939628994854990497409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f043a2c907fa47a4
  have hBridge2 : q11EdgeS004G020082F01AtanP2 = N3.frac (1430053931473556765316468191633532283580161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60957ab81d679938
  have hBridge3 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge10 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1430053931473556765316468191633532283580161 : Int) * (1195848623979455338369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1710128026169063176053383926537230177949827939628994854990497409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F01AtanP2 * (q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (1710128026169063176053383926537230177949827939628994854990497409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1710128026169063176053383926537230177949827939628994854990497409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1710128026169063176053383926537230177949827939628994854990497409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F01AtanP2 * (q11EdgeS004G020082F01AtanDown ^ 2)) = q11EdgeS004G020082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01AtanDown ^ 2) 2 q11EdgeS004G020082F01AtanP2 q11EdgeS004G020082F01AtanP3 q11EdgeS004G020082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2834e5bfa6b3ccf0 : q11EdgeS004G020082F01AtanP4 = N3.frac (2045054246922976188809175602940984838309335327112147435529118264655795535011712785921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanP4_exact : (q11EdgeS004G020082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G020082F01AtanP4 = N3.frac (2045054246922976188809175602940984838309335327112147435529118264655795535011712785921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2834e5bfa6b3ccf0
  have hBridge2 : q11EdgeS004G020082F01AtanP3 = N3.frac (1710128026169063176053383926537230177949827939628994854990497409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f043a2c907fa47a4
  have hBridge3 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge10 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1710128026169063176053383926537230177949827939628994854990497409 : Int) * (1195848623979455338369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2045054246922976188809175602940984838309335327112147435529118264655795535011712785921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F01AtanP3 * (q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (2045054246922976188809175602940984838309335327112147435529118264655795535011712785921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2045054246922976188809175602940984838309335327112147435529118264655795535011712785921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2045054246922976188809175602940984838309335327112147435529118264655795535011712785921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F01AtanP3 * (q11EdgeS004G020082F01AtanDown ^ 2)) = q11EdgeS004G020082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01AtanDown ^ 2) 3 q11EdgeS004G020082F01AtanP3 q11EdgeS004G020082F01AtanP4 q11EdgeS004G020082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6798b3ab929c2cc9 : q11EdgeS004G020082F01AtanP5 = N3.frac (2445575307146182361852144774632792590506598195316684864058591019269170801973965332976898169895496714302849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanP5_exact : (q11EdgeS004G020082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G020082F01AtanP5 = N3.frac (2445575307146182361852144774632792590506598195316684864058591019269170801973965332976898169895496714302849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6798b3ab929c2cc9
  have hBridge2 : q11EdgeS004G020082F01AtanP4 = N3.frac (2045054246922976188809175602940984838309335327112147435529118264655795535011712785921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2834e5bfa6b3ccf0
  have hBridge3 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge10 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2045054246922976188809175602940984838309335327112147435529118264655795535011712785921 : Int) * (1195848623979455338369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2445575307146182361852144774632792590506598195316684864058591019269170801973965332976898169895496714302849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F01AtanP4 * (q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (2445575307146182361852144774632792590506598195316684864058591019269170801973965332976898169895496714302849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2445575307146182361852144774632792590506598195316684864058591019269170801973965332976898169895496714302849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2445575307146182361852144774632792590506598195316684864058591019269170801973965332976898169895496714302849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F01AtanP4 * (q11EdgeS004G020082F01AtanDown ^ 2)) = q11EdgeS004G020082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01AtanDown ^ 2) 4 q11EdgeS004G020082F01AtanP4 q11EdgeS004G020082F01AtanP5 q11EdgeS004G020082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_02038ad220ac29b4 : q11EdgeS004G020082F01AtanP6 = N3.frac (2924537865888896027095510207315742407788255438741778836130436586351052403312042412227625475620313350755136965303751689235713281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanP6_exact : (q11EdgeS004G020082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G020082F01AtanP6 = N3.frac (2924537865888896027095510207315742407788255438741778836130436586351052403312042412227625475620313350755136965303751689235713281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02038ad220ac29b4
  have hBridge2 : q11EdgeS004G020082F01AtanP5 = N3.frac (2445575307146182361852144774632792590506598195316684864058591019269170801973965332976898169895496714302849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6798b3ab929c2cc9
  have hBridge3 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-34581044287 : Int) * (-34581044287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1195848623979455338369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082F01AtanDown ^ 2) = (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanDown) := pow_two q11EdgeS004G020082F01AtanDown
  have hBridge10 : (q11EdgeS004G020082F01AtanDown ^ 2) = N3.frac (1195848623979455338369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2445575307146182361852144774632792590506598195316684864058591019269170801973965332976898169895496714302849 : Int) * (1195848623979455338369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2924537865888896027095510207315742407788255438741778836130436586351052403312042412227625475620313350755136965303751689235713281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082F01AtanP5 * (q11EdgeS004G020082F01AtanDown ^ 2)) = N3.frac (2924537865888896027095510207315742407788255438741778836130436586351052403312042412227625475620313350755136965303751689235713281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2924537865888896027095510207315742407788255438741778836130436586351052403312042412227625475620313350755136965303751689235713281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2924537865888896027095510207315742407788255438741778836130436586351052403312042412227625475620313350755136965303751689235713281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082F01AtanP5 * (q11EdgeS004G020082F01AtanDown ^ 2)) = q11EdgeS004G020082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082F01AtanDown ^ 2) 5 q11EdgeS004G020082F01AtanP5 q11EdgeS004G020082F01AtanP6 q11EdgeS004G020082F01AtanP5_exact hBridge19
def q11EdgeS004G020082F01AtanSeries : QI := ⟨((-4861155084421375079514523675821320555265913808897903436417334188244583546591554793312655187895353774860249551351950041548315219093662400687969521174963825580983 : Rat) / (45045 * 2 ^ 520)), ((-4861155084280755915364684141685701713717600272781197392680643514688138199783785336259850504323253324173730375112936458615535816676192596984606933647937110369353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G020082F01AtanShifted : QI := ⟨((3148611571204467836399561089045924220296113027891882478573413960877800273998286868591841353548483917505023824464447858370871373251807360806671311561635414302701639337934534649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3148611571217878324953472712498702288472351398559466649983840328318157533650800664785137545361785754239259576117414243579166405253693638859348918857289134341322339897967691783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G020082F01AtanPositive : QI := ⟨((20012761407242618605019495915366696168457081415372459907903941998354459620533900987823468402338101597247417249880438850831062810206038456547754853121325809802162579834178320377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20012761407256029093647132478785815091900691850986843681220167686276821806907552213854709767580927716644011452187815412418788687551187706299737556077534233605826872156843198471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G020082F01AtanValue : QI := ⟨((1492321586237 : Rat) / 1099511627776), ((1492321586239 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_be6b7eed244981e8 : q11EdgeS004G020082F01AtanSeries.lo = N3.frac (-4861155084421375079514523675821320555265913808897903436417334188244583546591554793312655187895353774860249551351950041548315219093662400687969521174963825580983) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_813df1aa224ce07a : q11EdgeS004G020082F01AtanSeries.hi = N3.frac (-4861155084280755915364684141685701713717600272781197392680643514688138199783785336259850504323253324173730375112936458615535816676192596984606933647937110369353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanSeries_exact : atser q11EdgeS004G020082F01AtanRatio = q11EdgeS004G020082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082F01AtanRatio q11EdgeS004G020082F01AtanDown q11EdgeS004G020082F01AtanUp q11EdgeS004G020082F01AtanH0 q11EdgeS004G020082F01AtanP6 q11EdgeS004G020082F01AtanSeries
    q11EdgeS004G020082F01AtanDown_exact q11EdgeS004G020082F01AtanUp_exact q11EdgeS004G020082F01AtanH0_exact q11EdgeS004G020082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F01AtanDown = N3.frac (-34581044287) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082F01AtanUp = N3.frac (-17290522143) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G020082F01AtanH0 = N3.frac (8944547341011522133067147912666584518133270675983736992576584408438520940914015941341949678506107623853822634603470718380613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_67a3b5ddda7495b3
  have hBridge7 : q11EdgeS004G020082F01AtanP6 = N3.frac (2924537865888896027095510207315742407788255438741778836130436586351052403312042412227625475620313350755136965303751689235713281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_02038ad220ac29b4
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-34581044287 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34581044286 rfl
  have hBridge11 : q11EdgeS004G020082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-34581044287 : Int) * (8944547341011522133067147912666584518133270675983736992576584408438520940914015941341949678506107623853822634603470718380613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-309311787726687538260875749112702767486595187814352036232051055667406189174524495526569956043345119740477378141465639596227683075207931 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanH0) = N3.frac (-309311787726687538260875749112702767486595187814352036232051055667406189174524495526569956043345119740477378141465639596227683075207931) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G020082F01AtanDown) = N3.frac (34581044287) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-34581044287) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (34581044287 : Int) * (2924537865888896027095510207315742407788255438741778836130436586351052403312042412227625475620313350755136965303751689235713281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (101133573459312380134528190458046239596009675045598069489385943301250842887991524137665826897275494779280756289919819572711262152295075647 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G020082F01AtanDown) * q11EdgeS004G020082F01AtanP6) = N3.frac (101133573459312380134528190458046239596009675045598069489385943301250842887991524137665826897275494779280756289919819572711262152295075647) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (101133573459312380134528190458046239596009675045598069489385943301250842887991524137665826897275494779280756289919819572711262152295075647 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (101133573459312380134528190458046239596009675045598069489385943301250842887991524137665826897275494779280756289919819572711262152295075647 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G020082F01AtanDown) * q11EdgeS004G020082F01AtanP6) / (13 : Rat)) = N3.frac (101133573459312380134528190458046239596009675045598069489385943301250842887991524137665826897275494779280756289919819572711262152295075647) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-309311787726687538260875749112702767486595187814352036232051055667406189174524495526569956043345119740477378141465639596227683075207931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (101133573459312380134528190458046239596009675045598069489385943301250842887991524137665826897275494779280756289919819572711262152295075647 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4861155084421375079514523675821320555265913808897903436417334188244583546591554793312655187895353774860249551351950041548315219093662400687969521174963825580983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanH0) - (((-q11EdgeS004G020082F01AtanDown) * q11EdgeS004G020082F01AtanP6) / (13 : Rat))) = N3.frac (-4861155084421375079514523675821320555265913808897903436417334188244583546591554793312655187895353774860249551351950041548315219093662400687969521174963825580983) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-309311787726687538260875749112702767486595187814352036232051055667406189174524495526569956043345119740477378141465639596227683075207931 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (101133573459312380134528190458046239596009675045598069489385943301250842887991524137665826897275494779280756289919819572711262152295075647 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4861155084421375078813668011748285760933633449023642996016987140178588925030110206234986846681572512586225370953830862727899578004518051049080474459558951347273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanH0) + (((-q11EdgeS004G020082F01AtanDown) * q11EdgeS004G020082F01AtanP6) / (13 : Rat))) = N3.frac (-4861155084421375078813668011748285760933633449023642996016987140178588925030110206234986846681572512586225370953830862727899578004518051049080474459558951347273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-17290522143 : Int) * 1099511627776 - (-34581044287 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G020082F01AtanUp - q11EdgeS004G020082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-4861155084421375078813668011748285760933633449023642996016987140178588925030110206234986846681572512586225370953830862727899578004518051049080474459558951347273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4861155084280755915364684141685701713717600272781197392680643514688138199783785336259850504323253324173730375112936458615535816676192596984606933647937110369353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanH0) + (((-q11EdgeS004G020082F01AtanDown) * q11EdgeS004G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G020082F01AtanUp - q11EdgeS004G020082F01AtanDown)) = N3.frac (-4861155084280755915364684141685701713717600272781197392680643514688138199783785336259850504323253324173730375112936458615535816676192596984606933647937110369353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G020082F01AtanSeries.lo = N3.frac (-4861155084421375079514523675821320555265913808897903436417334188244583546591554793312655187895353774860249551351950041548315219093662400687969521174963825580983) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be6b7eed244981e8
  have hBridge53 : q11EdgeS004G020082F01AtanSeries.hi = N3.frac (-4861155084280755915364684141685701713717600272781197392680643514688138199783785336259850504323253324173730375112936458615535816676192596984606933647937110369353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_813df1aa224ce07a
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-4861155084421375079514523675821320555265913808897903436417334188244583546591554793312655187895353774860249551351950041548315219093662400687969521174963825580983 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4861155084421375079514523675821320555265913808897903436417334188244583546591554793312655187895353774860249551351950041548315219093662400687969521174963825580983 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanH0) - (((-q11EdgeS004G020082F01AtanDown) * q11EdgeS004G020082F01AtanP6) / (13 : Rat))) = q11EdgeS004G020082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-4861155084280755915364684141685701713717600272781197392680643514688138199783785336259850504323253324173730375112936458615535816676192596984606933647937110369353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4861155084280755915364684141685701713717600272781197392680643514688138199783785336259850504323253324173730375112936458615535816676192596984606933647937110369353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G020082F01AtanDown * q11EdgeS004G020082F01AtanH0) + (((-q11EdgeS004G020082F01AtanDown) * q11EdgeS004G020082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G020082F01AtanUp - q11EdgeS004G020082F01AtanDown)) = q11EdgeS004G020082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9b788dc26043ac13 : q11EdgeS004G020082F01AtanShifted.lo = N3.frac (3148611571204467836399561089045924220296113027891882478573413960877800273998286868591841353548483917505023824464447858370871373251807360806671311561635414302701639337934534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca9f14ba1f387f23 : q11EdgeS004G020082F01AtanShifted.hi = N3.frac (3148611571217878324953472712498702288472351398559466649983840328318157533650800664785137545361785754239259576117414243579166405253693638859348918857289134341322339897967691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanShifted_exact : atanS q11EdgeS004G020082F01AtanReduced = q11EdgeS004G020082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082F01AtanReduced q11EdgeS004G020082F01AtanRatio q11EdgeS004G020082F01AtanIndex q11EdgeS004G020082F01AtanSeries q11EdgeS004G020082F01AtanShifted
    q11EdgeS004G020082F01AtanIndex_exact q11EdgeS004G020082F01AtanRatio_exact q11EdgeS004G020082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082F01AtanSeries.lo = N3.frac (-4861155084421375079514523675821320555265913808897903436417334188244583546591554793312655187895353774860249551351950041548315219093662400687969521174963825580983) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be6b7eed244981e8
  have hBridge9 : q11EdgeS004G020082F01AtanSeries.hi = N3.frac (-4861155084280755915364684141685701713717600272781197392680643514688138199783785336259850504323253324173730375112936458615535816676192596984606933647937110369353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_813df1aa224ce07a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4861155084421375079514523675821320555265913808897903436417334188244583546591554793312655187895353774860249551351950041548315219093662400687969521174963825580983 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3148611571204467836399561089045924220296113027891882478573413960877800273998286868591841353548483917505023824464447858370871373251807360806671311561635414302701639337934534649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G020082F01AtanSeries.lo) = N3.frac (3148611571204467836399561089045924220296113027891882478573413960877800273998286868591841353548483917505023824464447858370871373251807360806671311561635414302701639337934534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4861155084280755915364684141685701713717600272781197392680643514688138199783785336259850504323253324173730375112936458615535816676192596984606933647937110369353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3148611571217878324953472712498702288472351398559466649983840328318157533650800664785137545361785754239259576117414243579166405253693638859348918857289134341322339897967691783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G020082F01AtanSeries.hi) = N3.frac (3148611571217878324953472712498702288472351398559466649983840328318157533650800664785137545361785754239259576117414243579166405253693638859348918857289134341322339897967691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082F01AtanShifted.lo = N3.frac (3148611571204467836399561089045924220296113027891882478573413960877800273998286868591841353548483917505023824464447858370871373251807360806671311561635414302701639337934534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b788dc26043ac13
  have hBridge21 : q11EdgeS004G020082F01AtanShifted.hi = N3.frac (3148611571217878324953472712498702288472351398559466649983840328318157533650800664785137545361785754239259576117414243579166405253693638859348918857289134341322339897967691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca9f14ba1f387f23
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3148611571204467836399561089045924220296113027891882478573413960877800273998286868591841353548483917505023824464447858370871373251807360806671311561635414302701639337934534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3148611571204467836399561089045924220296113027891882478573413960877800273998286868591841353548483917505023824464447858370871373251807360806671311561635414302701639337934534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G020082F01AtanSeries.lo) = q11EdgeS004G020082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3148611571217878324953472712498702288472351398559466649983840328318157533650800664785137545361785754239259576117414243579166405253693638859348918857289134341322339897967691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3148611571217878324953472712498702288472351398559466649983840328318157533650800664785137545361785754239259576117414243579166405253693638859348918857289134341322339897967691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G020082F01AtanSeries.hi) = q11EdgeS004G020082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aa304bb291010cdd : q11EdgeS004G020082F01AtanPositive.lo = N3.frac (20012761407242618605019495915366696168457081415372459907903941998354459620533900987823468402338101597247417249880438850831062810206038456547754853121325809802162579834178320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2268f0e5b18e296 : q11EdgeS004G020082F01AtanPositive.hi = N3.frac (20012761407256029093647132478785815091900691850986843681220167686276821806907552213854709767580927716644011452187815412418788687551187706299737556077534233605826872156843198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082F01AtanPositive_exact : atanP q11EdgeS004G020082F01AtanMagnitude = q11EdgeS004G020082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082F01AtanMagnitude q11EdgeS004G020082F01AtanReduced q11EdgeS004G020082F01AtanShifted q11EdgeS004G020082F01AtanPositive
    q11EdgeS004G020082F01AtanReduced_exact q11EdgeS004G020082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F01AtanMagnitude = N3.frac (20554690021024843490789) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (1 : Int) * 4457155457550000000000 < (20554690021024843490789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16097534563474843490788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082F01AtanShifted.lo = N3.frac (3148611571204467836399561089045924220296113027891882478573413960877800273998286868591841353548483917505023824464447858370871373251807360806671311561635414302701639337934534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b788dc26043ac13
  have hBridge24 : q11EdgeS004G020082F01AtanShifted.hi = N3.frac (3148611571217878324953472712498702288472351398559466649983840328318157533650800664785137545361785754239259576117414243579166405253693638859348918857289134341322339897967691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca9f14ba1f387f23
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3148611571217878324953472712498702288472351398559466649983840328318157533650800664785137545361785754239259576117414243579166405253693638859348918857289134341322339897967691783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20012761407242618605019495915366696168457081415372459907903941998354459620533900987823468402338101597247417249880438850831062810206038456547754853121325809802162579834178320377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082F01AtanShifted.hi) = N3.frac (20012761407242618605019495915366696168457081415372459907903941998354459620533900987823468402338101597247417249880438850831062810206038456547754853121325809802162579834178320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3148611571204467836399561089045924220296113027891882478573413960877800273998286868591841353548483917505023824464447858370871373251807360806671311561635414302701639337934534649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20012761407256029093647132478785815091900691850986843681220167686276821806907552213854709767580927716644011452187815412418788687551187706299737556077534233605826872156843198471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082F01AtanShifted.lo) = N3.frac (20012761407256029093647132478785815091900691850986843681220167686276821806907552213854709767580927716644011452187815412418788687551187706299737556077534233605826872156843198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082F01AtanPositive.lo = N3.frac (20012761407242618605019495915366696168457081415372459907903941998354459620533900987823468402338101597247417249880438850831062810206038456547754853121325809802162579834178320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa304bb291010cdd
  have hBridge46 : q11EdgeS004G020082F01AtanPositive.hi = N3.frac (20012761407256029093647132478785815091900691850986843681220167686276821806907552213854709767580927716644011452187815412418788687551187706299737556077534233605826872156843198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2268f0e5b18e296
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20012761407242618605019495915366696168457081415372459907903941998354459620533900987823468402338101597247417249880438850831062810206038456547754853121325809802162579834178320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20012761407242618605019495915366696168457081415372459907903941998354459620533900987823468402338101597247417249880438850831062810206038456547754853121325809802162579834178320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082F01AtanShifted.hi) = q11EdgeS004G020082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20012761407256029093647132478785815091900691850986843681220167686276821806907552213854709767580927716644011452187815412418788687551187706299737556077534233605826872156843198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20012761407256029093647132478785815091900691850986843681220167686276821806907552213854709767580927716644011452187815412418788687551187706299737556077534233605826872156843198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082F01AtanShifted.lo) = q11EdgeS004G020082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082F01AtanValue_exact : atanI q11EdgeS004G020082F01AtanArgument = q11EdgeS004G020082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082F01AtanArgument q11EdgeS004G020082F01AtanMagnitude q11EdgeS004G020082F01AtanPositive q11EdgeS004G020082F01AtanValue
    q11EdgeS004G020082F01AtanMagnitude_exact q11EdgeS004G020082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F01AtanArgument = N3.frac (20554690021024843490789) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (0 : Int) * 4457155457550000000000 ≤ (20554690021024843490789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20554690021024843490789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082F01AtanPositive.lo = N3.frac (20012761407242618605019495915366696168457081415372459907903941998354459620533900987823468402338101597247417249880438850831062810206038456547754853121325809802162579834178320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa304bb291010cdd
  have hBridge10 : q11EdgeS004G020082F01AtanPositive.hi = N3.frac (20012761407256029093647132478785815091900691850986843681220167686276821806907552213854709767580927716644011452187815412418788687551187706299737556077534233605826872156843198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2268f0e5b18e296
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1492321586237 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20012761407242618605019495915366696168457081415372459907903941998354459620533900987823468402338101597247417249880438850831062810206038456547754853121325809802162579834178320377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10567513920945015745785849594953855189868250953410984330675197804944183112931983974651148657735561047098124711808771478534122510978781901145414618745069174472957197164899991552 rfl
  have hInt13 : (20012761407242618605019495915366696168457081415372459907903941998354459620533900987823468402338101597247417249880438850831062810206038456547754853121325809802162579834178320377 : Int) * 1099511627776 < ((1492321586237 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4177474072323155307688563394406065191291613142990001013552288162644851572972872557820541473146474228788044356843822861326896621132158851863303733781275017527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G020082F01AtanPositive.lo) = N3.frac (1492321586237) 1099511627776 := root129_rdn_cert (1492321586237 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1492321586239 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20012761407256029093647132478785815091900691850986843681220167686276821806907552213854709767580927716644011452187815412418788687551187706299737556077534233605826872156843198471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10567514107921058877001540240802772217499932095094298706549542888078694517135425170263754571132144060719813966666571560515876351335507158913707567708916467613317128443444330495 rfl
  have hInt17 : (20012761407256029093647132478785815091900691850986843681220167686276821806907552213854709767580927716644011452187815412418788687551187706299737556077534233605826872156843198471 : Int) * 1099511627776 ≤ (1492321586239 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4177473885347112176472872748557148163659932001306686637677943079510340168769431362207935559749891215166355101986022779345142780775433594095010784817427724386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G020082F01AtanPositive.hi) = N3.frac (1492321586239) 1099511627776 := root129_rup_cert (1492321586239 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082F01AtanValue.lo = N3.frac (1492321586237) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G020082F01AtanValue.hi = N3.frac (1492321586239) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1492321586237 : Int) * 1099511627776 = (1492321586237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082F01AtanPositive.lo) = q11EdgeS004G020082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1492321586239 : Int) * 1099511627776 = (1492321586239 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082F01AtanPositive.hi) = q11EdgeS004G020082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082F01 : EV := ⟨⟨((289409649103 : Rat) / 137438953472), ((1157638596415 : Rat) / 549755813888)⟩, ⟨((2848906131069 : Rat) / 2199023255552), ((2848906131071 : Rat) / 2199023255552)⟩, ⟨((1492321586237 : Rat) / 1099511627776), ((1492321586239 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G020082F01AtU_exact : edge q11EdgeS004G020082F01U q11EdgeS004G020082Y = q11EdgeS004G020082F01 := by
  refine q11Edge082_exact q11EdgeS004G020082F01U q11EdgeS004G020082Y q11EdgeS004G020082F01LogArgument q11EdgeS004G020082F01AtanArgument q11EdgeS004G020082F01LogValue q11EdgeS004G020082F01AtanValue q11EdgeS004G020082F01
    q11EdgeS004G020082F01LogArgument_exact q11EdgeS004G020082F01AtanArgument_exact q11EdgeS004G020082F01LogValue_exact q11EdgeS004G020082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082F01U = N3.frac (20554690021024843490789) (5757660409708729805000) := rfl
  have hBridge5 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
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
  have hInt17 : 0 < (5757660409708729805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5757660409708729804999 rfl
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (20554690021024843490789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20554690021024843490789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082F01LogValue.lo = N3.frac (2848906131069) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G020082F01LogValue.hi = N3.frac (2848906131071) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2848906131069 : Int) * (2199023255552 : Int) = (2848906131069 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.lo) = N3.frac (2848906131069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2848906131071 : Int) * (2199023255552 : Int) = (2848906131071 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.hi) = N3.frac (2848906131071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082F01AtanValue.lo = N3.frac (1492321586237) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G020082F01AtanValue.hi = N3.frac (1492321586239) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2848906131069 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (649882875517 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.lo) - (1 : Rat)) = N3.frac (649882875517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20554690021024843490789 : Int) * (649882875517 : Int) * (12661229138520553163865834127360000 : Int) = (13358141056224210475088835423112913 : Int) * 5757660409708729805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.lo) - (1 : Rat))) = N3.frac (13358141056224210475088835423112913) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (1492321586237 : Int) * (9891585264469182159270182912 : Int) = (10392983285181121121467734375 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082F01AtanValue.lo) = N3.frac (10392983285181121121467734375) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((13358141056224210475088835423112913 : Int) * 9891585264469182159270182912 + (10392983285181121121467734375 : Int) * 12661229138520553163865834127360000) * (12661229138520553163865834127360000 : Int) = (26661159661256045510567535423112913 : Int) * 12661229138520553163865834127360000 * 9891585264469182159270182912 := rfl
  have hBridge57 : ((q11EdgeS004G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F01AtanValue.lo)) = N3.frac (26661159661256045510567535423112913) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2848906131071 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (649882875519 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.hi) - (1 : Rat)) = N3.frac (649882875519) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20554690021024843490789 : Int) * (649882875519 : Int) * (12661229138520553163865834127360000 : Int) = (13358141056265319855130885110094491 : Int) * 5757660409708729805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.hi) - (1 : Rat))) = N3.frac (13358141056265319855130885110094491) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (1492321586239 : Int) * (9891585264469182159270182912 : Int) = (10392983285195049732272578125 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082F01AtanValue.hi) = N3.frac (10392983285195049732272578125) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((13358141056265319855130885110094491 : Int) * 9891585264469182159270182912 + (10392983285195049732272578125 : Int) * 12661229138520553163865834127360000) * (12661229138520553163865834127360000 : Int) = (26661159661314983512439785110094491 : Int) * 12661229138520553163865834127360000 * 9891585264469182159270182912 := rfl
  have hBridge77 : ((q11EdgeS004G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F01AtanValue.hi)) = N3.frac (26661159661314983512439785110094491) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12661229138520553163865834127360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2315277192824 : Int) * 12661229138520553163865834127360000 ≤ (26661159661256045510567535423112913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8165186381907772490141371610431488 rfl
  have hInt80 : (26661159661256045510567535423112913 : Int) * 1099511627776 < ((2315277192824 : Int)+1) * 12661229138520553163865834127360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4496042756612780673724462516928511 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F01AtanValue.lo))) = N3.frac (2315277192824) 1099511627776 := root129_rdn_cert (2315277192824 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12661229138520553163865834127360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2315277192830 : Int)-1) * 12661229138520553163865834127360000 < (26661159661314983512439785110094491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9662059065727195607033503878742015 rfl
  have hInt84 : (26661159661314983512439785110094491 : Int) * 1099511627776 ≤ (2315277192830 : Int) * 12661229138520553163865834127360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2999170072793357556832330248617984 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F01AtanValue.hi))) = N3.frac (2315277192830) 1099511627776 := root129_rup_cert (2315277192830 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082F01.g.lo = N3.frac (289409649103) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2315277192824 : Int) * 137438953472 = (289409649103 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F01AtanValue.lo))) = q11EdgeS004G020082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082F01.g.hi = N3.frac (1157638596415) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2315277192830 : Int) * 549755813888 = (1157638596415 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082F01AtanValue.hi))) = q11EdgeS004G020082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082F01.l.lo = N3.frac (2848906131069) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2848906131069 : Int) * 2199023255552 = (2848906131069 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.lo) = q11EdgeS004G020082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082F01.l.hi = N3.frac (2848906131071) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2848906131071 : Int) * 2199023255552 = (2848906131071 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082F01LogValue.hi) = q11EdgeS004G020082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082F01.a.lo = N3.frac (1492321586237) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1492321586237 : Int) * 1099511627776 = (1492321586237 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G020082F01AtanValue.lo = q11EdgeS004G020082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082F01.a.hi = N3.frac (1492321586239) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1492321586239 : Int) * 1099511627776 = (1492321586239 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G020082F01AtanValue.hi = q11EdgeS004G020082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082F01_exact : edge (q11EdgeS004G020082X + frequencyEdge 1) q11EdgeS004G020082Y = q11EdgeS004G020082F01 := by
  rw [q11EdgeS004G020082F01U_exact]
  exact q11EdgeS004G020082F01AtU_exact

end Li2Lean.P0.Q11Data
end
