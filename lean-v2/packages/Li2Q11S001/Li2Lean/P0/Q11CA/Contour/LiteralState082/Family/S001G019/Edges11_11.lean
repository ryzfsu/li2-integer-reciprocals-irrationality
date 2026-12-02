/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G019.Coordinates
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
def q11EdgeS001G019082F02U : Rat := ((1534781432934781687469 : Rat) / 313151729055571405000)
def q11EdgeS001G019082F02LogArgument : Rat := ((2356622088237692405226069604443391191625961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082F02AtanArgument : Rat := ((1534781432934781687469 : Rat) / 32680902012500000000)
theorem q11EdgeS001G019082F02U_exact : q11EdgeS001G019082X + frequencyEdge 2 = q11EdgeS001G019082F02U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 2 + (5 : Int) * 313151729055571405000) * (313151729055571405000 : Int) = (1534781432934781687469 : Int) * 313151729055571405000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G019082X + frequencyEdge 2) = N3.frac (1534781432934781687469) (313151729055571405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082F02U = N3.frac (1534781432934781687469) (313151729055571405000) := rfl
  have hInt9 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1534781432934781687469 : Int) * 313151729055571405000 = (1534781432934781687469 : Int) * 313151729055571405000 := rfl
  have hBridge12 : (q11EdgeS001G019082X + frequencyEdge 2) = q11EdgeS001G019082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082F02LogArgument_exact : q11EdgeS001G019082F02U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082F02LogArgument := by
  have hBridge1 : q11EdgeS001G019082F02U = N3.frac (1534781432934781687469) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1534781432934781687469 : Int) * (1534781432934781687469 : Int) * (98064005410494004120506671053674025000000 : Int) = (2355554046881341778675913354443391191625961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082F02U * q11EdgeS001G019082F02U) = N3.frac (2355554046881341778675913354443391191625961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02U ^ 2) = (q11EdgeS001G019082F02U * q11EdgeS001G019082F02U) := pow_two q11EdgeS001G019082F02U
  have hBridge8 : (q11EdgeS001G019082F02U ^ 2) = N3.frac (2355554046881341778675913354443391191625961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt10 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6536180402500000 : Int) * (6536180402500000 : Int) * (3922560216419760164820266842146961 : Int) = (42721654254025062006250000000000 : Int) * 62630345811114281 * 62630345811114281 := rfl
  have hBridge14 : (q11EdgeS001G019082Y * q11EdgeS001G019082Y) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G019082Y ^ 2) = (q11EdgeS001G019082Y * q11EdgeS001G019082Y) := pow_two q11EdgeS001G019082Y
  have hBridge16 : (q11EdgeS001G019082Y ^ 2) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := hBridge15.trans hBridge14
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2355554046881341778675913354443391191625961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (2356622088237692405226069604443391191625961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082F02U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (2356622088237692405226069604443391191625961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082F02LogArgument = N3.frac (2356622088237692405226069604443391191625961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2356622088237692405226069604443391191625961 : Int) * 98064005410494004120506671053674025000000 = (2356622088237692405226069604443391191625961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082F02U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082F02AtanArgument_exact : q11EdgeS001G019082F02U / q11EdgeS001G019082Y = q11EdgeS001G019082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G019082F02U = N3.frac (1534781432934781687469) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1534781432934781687469 : Int) * 62630345811114281 * (32680902012500000000 : Int) = (1534781432934781687469 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082F02U / q11EdgeS001G019082Y) = N3.frac (1534781432934781687469) (32680902012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082F02AtanArgument = N3.frac (1534781432934781687469) (32680902012500000000) := rfl
  have hInt10 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1534781432934781687469 : Int) * 32680902012500000000 = (1534781432934781687469 : Int) * 32680902012500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082F02U / q11EdgeS001G019082Y) = q11EdgeS001G019082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082F02LogK : Int := 5
def q11EdgeS001G019082F02LogDown : Rat := ((825714981201 : Rat) / 1099511627776)
def q11EdgeS001G019082F02LogUp : Rat := ((412857490601 : Rat) / 549755813888)
def q11EdgeS001G019082F02LogY : Rat := ((-273796646575 : Rat) / 1925226608977)
theorem q11EdgeS001G019082F02LogK_exact : logRed q11EdgeS001G019082F02LogArgument = q11EdgeS001G019082F02LogK := by
  have hBridge1 : q11EdgeS001G019082F02LogArgument = N3.frac (2356622088237692405226069604443391191625961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-24440559160626463383781068377238970480359 : Int) * 2356622088237692405226069604443391191625961 + (587342535374848392977516961413507287210417 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082F02LogArgument.num = (2356622088237692405226069604443391191625961 : Int) ∧ q11EdgeS001G019082F02LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (-24440559160626463383781068377238970480359) (587342535374848392977516961413507287210417) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2356622088237692405226069604443391191625961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2356622088237692405226069604443391191625961 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2356622088237692405226069604443391191625961 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98064005410494004120506671053674025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98064005410494004120506671053674025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98064005410494004120506671053674025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1569024086567904065928106736858784400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2356622088237692405226069604443391191625961 : Int) * 1 * (1569024086567904065928106736858784400000000 : Int) = (2356622088237692405226069604443391191625961 : Int) * 98064005410494004120506671053674025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082F02LogArgument / pow2z (4 : Int)) = N3.frac (2356622088237692405226069604443391191625961) (1569024086567904065928106736858784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1569024086567904065928106736858784400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1569024086567904065928106736858784399999999 rfl
  have hInt41 : (4 : Int) * 1569024086567904065928106736858784400000000 < (2356622088237692405226069604443391191625961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793769918441460951965781865895035974877882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G019082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G019082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2356622088237692405226069604443391191625961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G019082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G019082F02LogDown_exact : rdn (q11EdgeS001G019082F02LogArgument / pow2z q11EdgeS001G019082F02LogK) = q11EdgeS001G019082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G019082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F02LogArgument = N3.frac (2356622088237692405226069604443391191625961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3138048173135808131856213473717568800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2356622088237692405226069604443391191625961 : Int) * 1 * (3138048173135808131856213473717568800000000 : Int) = (2356622088237692405226069604443391191625961 : Int) * 98064005410494004120506671053674025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F02LogArgument / pow2z q11EdgeS001G019082F02LogK) = N3.frac (2356622088237692405226069604443391191625961) (3138048173135808131856213473717568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3138048173135808131856213473717568800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825714981201 : Int) * 3138048173135808131856213473717568800000000 ≤ (2356622088237692405226069604443391191625961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2435274852512162366484262274776590450292736 rfl
  have hInt18 : (2356622088237692405226069604443391191625961 : Int) * 1099511627776 < ((825714981201 : Int)+1) * 3138048173135808131856213473717568800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702773320623645765371951198940978349707263 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082F02LogArgument / pow2z q11EdgeS001G019082F02LogK)) = N3.frac (825714981201) 1099511627776 := root129_rdn_cert (825714981201 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082F02LogDown = N3.frac (825714981201) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825714981201 : Int) * 1099511627776 = (825714981201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082F02LogArgument / pow2z q11EdgeS001G019082F02LogK)) = q11EdgeS001G019082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082F02LogUp_exact : rup (q11EdgeS001G019082F02LogArgument / pow2z q11EdgeS001G019082F02LogK) = q11EdgeS001G019082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G019082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F02LogArgument = N3.frac (2356622088237692405226069604443391191625961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3138048173135808131856213473717568800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2356622088237692405226069604443391191625961 : Int) * 1 * (3138048173135808131856213473717568800000000 : Int) = (2356622088237692405226069604443391191625961 : Int) * 98064005410494004120506671053674025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F02LogArgument / pow2z q11EdgeS001G019082F02LogK) = N3.frac (2356622088237692405226069604443391191625961) (3138048173135808131856213473717568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3138048173135808131856213473717568800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825714981202 : Int)-1) * 3138048173135808131856213473717568800000000 < (2356622088237692405226069604443391191625961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2435274852512162366484262274776590450292735 rfl
  have hInt18 : (2356622088237692405226069604443391191625961 : Int) * 1099511627776 ≤ (825714981202 : Int) * 3138048173135808131856213473717568800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 702773320623645765371951198940978349707264 rfl
  have hBridge19 : (rup (q11EdgeS001G019082F02LogArgument / pow2z q11EdgeS001G019082F02LogK)) = N3.frac (825714981202) 1099511627776 := root129_rup_cert (825714981202 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082F02LogUp = N3.frac (412857490601) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825714981202 : Int) * 549755813888 = (412857490601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082F02LogArgument / pow2z q11EdgeS001G019082F02LogK)) = q11EdgeS001G019082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082F02LogY_exact : logCoordinate q11EdgeS001G019082F02LogDown = q11EdgeS001G019082F02LogY := by
  have hBridge1 : q11EdgeS001G019082F02LogDown = N3.frac (825714981201) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((825714981201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273796646575 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082F02LogDown - (1 : Rat)) = N3.frac (-273796646575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((825714981201 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925226608977 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082F02LogDown + (1 : Rat)) = N3.frac (1925226608977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273796646575 : Int) * 1099511627776 * (1925226608977 : Int) = (-273796646575 : Int) * 1099511627776 * (1925226608977 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082F02LogDown - (1 : Rat)) / (q11EdgeS001G019082F02LogDown + (1 : Rat))) = N3.frac (-273796646575) (1925226608977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082F02LogDown = ((q11EdgeS001G019082F02LogDown - (1 : Rat)) / (q11EdgeS001G019082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082F02LogDown = N3.frac (-273796646575) (1925226608977) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt23 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273796646575 : Int) * 1925226608977 = (-273796646575 : Int) * 1925226608977 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082F02LogDown = q11EdgeS001G019082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082F02LogH0 : Rat := ((69728067509494176855646691946499276067248786001872361979445703338462119207020625153783572074214841498378228922333671026531876 : Rat) / 69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251)
def q11EdgeS001G019082F02LogH1 : Rat := ((6304979735866870345134430708009707262878450766310844749695677900541172718933623569885641400920590273 : Rat) / 18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819)
def q11EdgeS001G019082F02LogH2 : Rat := ((5115103089921989297742195599770856084944908144235848000731677339388847903136 : Rat) / 25205558917367921746560024851259086006840824361595640022455547745931568375055)
def q11EdgeS001G019082F02LogH3 : Rat := ((197403315219217767204564094653959616644355356960537 : Rat) / 1360074245033782184242226442067158458231957059316259)
def q11EdgeS001G019082F02LogH4 : Rat := ((41446153888125302159927444 : Rat) / 366943252095394767241666371)
def q11EdgeS001G019082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082F02LogP1 : Rat := ((74964603675715459230625 : Rat) / 3706497495913078456986529)
def q11EdgeS001G019082F02LogP2 : Rat := ((5619691804257091740964358977004436516937890625 : Rat) / 13738123687209921052951782243102610689211687467841)
def q11EdgeS001G019082F02LogP3 : Rat := ((421277968885799220544132329968256424278180301511243084882472900390625 : Rat) / 50920321045187720700121262325775931326951160326455838429203126759457713889)
def q11EdgeS001G019082F02LogP4 : Rat := ((31580935974834327115213094561643397787443711624969121864293229434008321440407763824462890625 : Rat) / 188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281)
def q11EdgeS001G019082F02LogP5 : Rat := ((2367452349061599978132228049023585108184088490353415759874213854974687483022425343361464695940124974155426025390625 : Rat) / 699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649)
def q11EdgeS001G019082F02LogP6 : Rat := ((177475127068544416158272103700857529067123651604453468463644582064271729113216312237821035384438745200161551219264279298841953277587890625 : Rat) / 2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321)
theorem q11EdgeS001G019082F02LogH6_exact : hsum (q11EdgeS001G019082F02LogY ^ 2) 6 0 = q11EdgeS001G019082F02LogH6 := by
  have hBridge1 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt2 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge6 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge8 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082F02LogH5_exact : hsum (q11EdgeS001G019082F02LogY ^ 2) 5 1 = q11EdgeS001G019082F02LogH5 := by
  have hBridge1 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt2 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge6 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge8 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74964603675715459230625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3706497495913078456986529 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH6)) = q11EdgeS001G019082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 5 0 q11EdgeS001G019082F02LogH6 q11EdgeS001G019082F02LogH5 q11EdgeS001G019082F02LogH6_exact hBridge32
theorem q11EdgeS001G019082F02LogH4_exact : hsum (q11EdgeS001G019082F02LogY ^ 2) 4 2 = q11EdgeS001G019082F02LogH4 := by
  have hBridge1 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt2 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge6 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge8 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F02LogH4 = N3.frac (41446153888125302159927444) (366943252095394767241666371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40771472455043863026851819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74964603675715459230625 : Int) * (1 : Int) * (40771472455043863026851819 : Int) = (74964603675715459230625 : Int) * 3706497495913078456986529 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH5) = N3.frac (74964603675715459230625) (40771472455043863026851819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40771472455043863026851819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366943252095394767241666371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40771472455043863026851819 + (74964603675715459230625 : Int) * 9) * (366943252095394767241666371 : Int) = (41446153888125302159927444 : Int) * 9 * 40771472455043863026851819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH5)) = N3.frac (41446153888125302159927444) (366943252095394767241666371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366943252095394767241666371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366943252095394767241666371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41446153888125302159927444 : Int) * 366943252095394767241666371 = (41446153888125302159927444 : Int) * 366943252095394767241666371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH5)) = q11EdgeS001G019082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 4 1 q11EdgeS001G019082F02LogH5 q11EdgeS001G019082F02LogH4 q11EdgeS001G019082F02LogH5_exact hBridge32
theorem q11EdgeS001G019082F02LogH3_exact : hsum (q11EdgeS001G019082F02LogY ^ 2) 3 3 = q11EdgeS001G019082F02LogH3 := by
  have hBridge1 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt2 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge6 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge8 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F02LogH3 = N3.frac (197403315219217767204564094653959616644355356960537) (1360074245033782184242226442067158458231957059316259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F02LogH4 = N3.frac (41446153888125302159927444) (366943252095394767241666371) := rfl
  have hInt19 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366943252095394767241666371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1360074245033782184242226442067158458231957059316259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74964603675715459230625 : Int) * (41446153888125302159927444 : Int) * (1360074245033782184242226442067158458231957059316259 : Int) = (3106994500106026598531745787222694039790062772500 : Int) * 3706497495913078456986529 * 366943252095394767241666371 := rfl
  have hBridge23 : ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH4) = N3.frac (3106994500106026598531745787222694039790062772500) (1360074245033782184242226442067158458231957059316259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1360074245033782184242226442067158458231957059316259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1360074245033782184242226442067158458231957059316259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1360074245033782184242226442067158458231957059316259 + (3106994500106026598531745787222694039790062772500 : Int) * 7) * (1360074245033782184242226442067158458231957059316259 : Int) = (197403315219217767204564094653959616644355356960537 : Int) * 7 * 1360074245033782184242226442067158458231957059316259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH4)) = N3.frac (197403315219217767204564094653959616644355356960537) (1360074245033782184242226442067158458231957059316259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1360074245033782184242226442067158458231957059316259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1360074245033782184242226442067158458231957059316259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197403315219217767204564094653959616644355356960537 : Int) * 1360074245033782184242226442067158458231957059316259 = (197403315219217767204564094653959616644355356960537 : Int) * 1360074245033782184242226442067158458231957059316259 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH4)) = q11EdgeS001G019082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 3 2 q11EdgeS001G019082F02LogH4 q11EdgeS001G019082F02LogH3 q11EdgeS001G019082F02LogH4_exact hBridge32
theorem q11EdgeS001G019082F02LogH2_exact : hsum (q11EdgeS001G019082F02LogY ^ 2) 2 4 = q11EdgeS001G019082F02LogH2 := by
  have hBridge1 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt2 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge6 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge8 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F02LogH2 = N3.frac (5115103089921989297742195599770856084944908144235848000731677339388847903136) (25205558917367921746560024851259086006840824361595640022455547745931568375055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F02LogH3 = N3.frac (197403315219217767204564094653959616644355356960537) (1360074245033782184242226442067158458231957059316259) := rfl
  have hInt19 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1360074245033782184242226442067158458231957059316259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5041111783473584349312004970251817201368164872319128004491109549186313675011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74964603675715459230625 : Int) * (197403315219217767204564094653959616644355356960537 : Int) * (5041111783473584349312004970251817201368164872319128004491109549186313675011 : Int) = (14798261289680989686038125903807776715348654383343999248113558040506845625 : Int) * 3706497495913078456986529 * 1360074245033782184242226442067158458231957059316259 := rfl
  have hBridge23 : ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH3) = N3.frac (14798261289680989686038125903807776715348654383343999248113558040506845625) (5041111783473584349312004970251817201368164872319128004491109549186313675011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5041111783473584349312004970251817201368164872319128004491109549186313675011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25205558917367921746560024851259086006840824361595640022455547745931568375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5041111783473584349312004970251817201368164872319128004491109549186313675011 + (14798261289680989686038125903807776715348654383343999248113558040506845625 : Int) * 5) * (25205558917367921746560024851259086006840824361595640022455547745931568375055 : Int) = (5115103089921989297742195599770856084944908144235848000731677339388847903136 : Int) * 5 * 5041111783473584349312004970251817201368164872319128004491109549186313675011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH3)) = N3.frac (5115103089921989297742195599770856084944908144235848000731677339388847903136) (25205558917367921746560024851259086006840824361595640022455547745931568375055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25205558917367921746560024851259086006840824361595640022455547745931568375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25205558917367921746560024851259086006840824361595640022455547745931568375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5115103089921989297742195599770856084944908144235848000731677339388847903136 : Int) * 25205558917367921746560024851259086006840824361595640022455547745931568375055 = (5115103089921989297742195599770856084944908144235848000731677339388847903136 : Int) * 25205558917367921746560024851259086006840824361595640022455547745931568375055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH3)) = q11EdgeS001G019082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 2 3 q11EdgeS001G019082F02LogH3 q11EdgeS001G019082F02LogH2 q11EdgeS001G019082F02LogH3_exact hBridge32
theorem q11EdgeS001G019082F02LogH1_exact : hsum (q11EdgeS001G019082F02LogY ^ 2) 1 5 = q11EdgeS001G019082F02LogH1 := by
  have hBridge1 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt2 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge6 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge8 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F02LogH1 = N3.frac (6304979735866870345134430708009707262878450766310844749695677900541172718933623569885641400920590273) (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F02LogH2 = N3.frac (5115103089921989297742195599770856084944908144235848000731677339388847903136) (25205558917367921746560024851259086006840824361595640022455547745931568375055) := rfl
  have hInt19 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25205558917367921746560024851259086006840824361595640022455547745931568375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74964603675715459230625 : Int) * (5115103089921989297742195599770856084944908144235848000731677339388847903136 : Int) * (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 : Int) = (76690335179285892418823682423076652507353498072550472945755515620882276015949984350656565416948000 : Int) * 3706497495913078456986529 * 25205558917367921746560024851259086006840824361595640022455547745931568375055 := rfl
  have hBridge23 : ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH2) = N3.frac (76690335179285892418823682423076652507353498072550472945755515620882276015949984350656565416948000) (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 + (76690335179285892418823682423076652507353498072550472945755515620882276015949984350656565416948000 : Int) * 3) * (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 : Int) = (6304979735866870345134430708009707262878450766310844749695677900541172718933623569885641400920590273 : Int) * 3 * 18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH2)) = N3.frac (6304979735866870345134430708009707262878450766310844749695677900541172718933623569885641400920590273) (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6304979735866870345134430708009707262878450766310844749695677900541172718933623569885641400920590273 : Int) * 18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 = (6304979735866870345134430708009707262878450766310844749695677900541172718933623569885641400920590273 : Int) * 18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH2)) = q11EdgeS001G019082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 1 4 q11EdgeS001G019082F02LogH2 q11EdgeS001G019082F02LogH1 q11EdgeS001G019082F02LogH2_exact hBridge32
theorem q11EdgeS001G019082F02LogH0_exact : hsum (q11EdgeS001G019082F02LogY ^ 2) 0 6 = q11EdgeS001G019082F02LogH0 := by
  have hBridge1 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt2 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge6 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge8 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F02LogH0 = N3.frac (69728067509494176855646691946499276067248786001872361979445703338462119207020625153783572074214841498378228922333671026531876) (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F02LogH1 = N3.frac (6304979735866870345134430708009707262878450766310844749695677900541172718933623569885641400920590273) (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819) := rfl
  have hInt19 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74964603675715459230625 : Int) * (6304979735866870345134430708009707262878450766310844749695677900541172718933623569885641400920590273 : Int) * (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 : Int) = (472650307082677073936542589397253861021002100577823009523547769328736171308190262252739262382937576878442345958441438710625 : Int) * 3706497495913078456986529 * 18684868202062753358146821076759891831113291804714882830249767154760871328753020756604954506510926819 := rfl
  have hBridge23 : ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH1) = N3.frac (472650307082677073936542589397253861021002100577823009523547769328736171308190262252739262382937576878442345958441438710625) (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 + (472650307082677073936542589397253861021002100577823009523547769328736171308190262252739262382937576878442345958441438710625 : Int) * 1) * (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 : Int) = (69728067509494176855646691946499276067248786001872361979445703338462119207020625153783572074214841498378228922333671026531876 : Int) * 1 * 69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH1)) = N3.frac (69728067509494176855646691946499276067248786001872361979445703338462119207020625153783572074214841498378228922333671026531876) (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69728067509494176855646691946499276067248786001872361979445703338462119207020625153783572074214841498378228922333671026531876 : Int) * 69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 = (69728067509494176855646691946499276067248786001872361979445703338462119207020625153783572074214841498378228922333671026531876 : Int) * 69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082F02LogY ^ 2) * q11EdgeS001G019082F02LogH1)) = q11EdgeS001G019082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 0 5 q11EdgeS001G019082F02LogH1 q11EdgeS001G019082F02LogH0 q11EdgeS001G019082F02LogH1_exact hBridge32
theorem q11EdgeS001G019082F02LogP0_exact : (q11EdgeS001G019082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082F02LogP0 := by
  have hBridge1 : q11EdgeS001G019082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082F02LogP1_exact : (q11EdgeS001G019082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082F02LogP1 := by
  have hBridge1 : q11EdgeS001G019082F02LogP1 = N3.frac (74964603675715459230625) (3706497495913078456986529) := rfl
  have hBridge2 : q11EdgeS001G019082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt4 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge8 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge10 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74964603675715459230625 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1 * 3706497495913078456986529 := rfl
  have hBridge15 : (q11EdgeS001G019082F02LogP0 * (q11EdgeS001G019082F02LogY ^ 2)) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74964603675715459230625 : Int) * 3706497495913078456986529 = (74964603675715459230625 : Int) * 3706497495913078456986529 := rfl
  have hBridge19 : (q11EdgeS001G019082F02LogP0 * (q11EdgeS001G019082F02LogY ^ 2)) = q11EdgeS001G019082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 0 q11EdgeS001G019082F02LogP0 q11EdgeS001G019082F02LogP1 q11EdgeS001G019082F02LogP0_exact hBridge19
theorem q11EdgeS001G019082F02LogP2_exact : (q11EdgeS001G019082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082F02LogP2 := by
  have hBridge1 : q11EdgeS001G019082F02LogP2 = N3.frac (5619691804257091740964358977004436516937890625) (13738123687209921052951782243102610689211687467841) := rfl
  have hBridge2 : q11EdgeS001G019082F02LogP1 = N3.frac (74964603675715459230625) (3706497495913078456986529) := rfl
  have hBridge3 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt4 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge8 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge10 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge9.trans hBridge8
  have hInt11 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13738123687209921052951782243102610689211687467841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74964603675715459230625 : Int) * (74964603675715459230625 : Int) * (13738123687209921052951782243102610689211687467841 : Int) = (5619691804257091740964358977004436516937890625 : Int) * 3706497495913078456986529 * 3706497495913078456986529 := rfl
  have hBridge15 : (q11EdgeS001G019082F02LogP1 * (q11EdgeS001G019082F02LogY ^ 2)) = N3.frac (5619691804257091740964358977004436516937890625) (13738123687209921052951782243102610689211687467841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13738123687209921052951782243102610689211687467841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13738123687209921052951782243102610689211687467841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5619691804257091740964358977004436516937890625 : Int) * 13738123687209921052951782243102610689211687467841 = (5619691804257091740964358977004436516937890625 : Int) * 13738123687209921052951782243102610689211687467841 := rfl
  have hBridge19 : (q11EdgeS001G019082F02LogP1 * (q11EdgeS001G019082F02LogY ^ 2)) = q11EdgeS001G019082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 1 q11EdgeS001G019082F02LogP1 q11EdgeS001G019082F02LogP2 q11EdgeS001G019082F02LogP1_exact hBridge19
theorem q11EdgeS001G019082F02LogP3_exact : (q11EdgeS001G019082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082F02LogP3 := by
  have hBridge1 : q11EdgeS001G019082F02LogP3 = N3.frac (421277968885799220544132329968256424278180301511243084882472900390625) (50920321045187720700121262325775931326951160326455838429203126759457713889) := rfl
  have hBridge2 : q11EdgeS001G019082F02LogP2 = N3.frac (5619691804257091740964358977004436516937890625) (13738123687209921052951782243102610689211687467841) := rfl
  have hBridge3 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt4 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge8 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge10 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge9.trans hBridge8
  have hInt11 : (13738123687209921052951782243102610689211687467841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50920321045187720700121262325775931326951160326455838429203126759457713889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5619691804257091740964358977004436516937890625 : Int) * (74964603675715459230625 : Int) * (50920321045187720700121262325775931326951160326455838429203126759457713889 : Int) = (421277968885799220544132329968256424278180301511243084882472900390625 : Int) * 13738123687209921052951782243102610689211687467841 * 3706497495913078456986529 := rfl
  have hBridge15 : (q11EdgeS001G019082F02LogP2 * (q11EdgeS001G019082F02LogY ^ 2)) = N3.frac (421277968885799220544132329968256424278180301511243084882472900390625) (50920321045187720700121262325775931326951160326455838429203126759457713889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50920321045187720700121262325775931326951160326455838429203126759457713889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50920321045187720700121262325775931326951160326455838429203126759457713889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421277968885799220544132329968256424278180301511243084882472900390625 : Int) * 50920321045187720700121262325775931326951160326455838429203126759457713889 = (421277968885799220544132329968256424278180301511243084882472900390625 : Int) * 50920321045187720700121262325775931326951160326455838429203126759457713889 := rfl
  have hBridge19 : (q11EdgeS001G019082F02LogP2 * (q11EdgeS001G019082F02LogY ^ 2)) = q11EdgeS001G019082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 2 q11EdgeS001G019082F02LogP2 q11EdgeS001G019082F02LogP3 q11EdgeS001G019082F02LogP2_exact hBridge19
theorem q11EdgeS001G019082F02LogP4_exact : (q11EdgeS001G019082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082F02LogP4 := by
  have hBridge1 : q11EdgeS001G019082F02LogP4 = N3.frac (31580935974834327115213094561643397787443711624969121864293229434008321440407763824462890625) (188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281) := rfl
  have hBridge2 : q11EdgeS001G019082F02LogP3 = N3.frac (421277968885799220544132329968256424278180301511243084882472900390625) (50920321045187720700121262325775931326951160326455838429203126759457713889) := rfl
  have hBridge3 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt4 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge8 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge10 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge9.trans hBridge8
  have hInt11 : (50920321045187720700121262325775931326951160326455838429203126759457713889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (421277968885799220544132329968256424278180301511243084882472900390625 : Int) * (74964603675715459230625 : Int) * (188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281 : Int) = (31580935974834327115213094561643397787443711624969121864293229434008321440407763824462890625 : Int) * 50920321045187720700121262325775931326951160326455838429203126759457713889 * 3706497495913078456986529 := rfl
  have hBridge15 : (q11EdgeS001G019082F02LogP3 * (q11EdgeS001G019082F02LogY ^ 2)) = N3.frac (31580935974834327115213094561643397787443711624969121864293229434008321440407763824462890625) (188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31580935974834327115213094561643397787443711624969121864293229434008321440407763824462890625 : Int) * 188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281 = (31580935974834327115213094561643397787443711624969121864293229434008321440407763824462890625 : Int) * 188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281 := rfl
  have hBridge19 : (q11EdgeS001G019082F02LogP3 * (q11EdgeS001G019082F02LogY ^ 2)) = q11EdgeS001G019082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 3 q11EdgeS001G019082F02LogP3 q11EdgeS001G019082F02LogP4 q11EdgeS001G019082F02LogP3_exact hBridge19
theorem q11EdgeS001G019082F02LogP5_exact : (q11EdgeS001G019082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082F02LogP5 := by
  have hBridge1 : q11EdgeS001G019082F02LogP5 = N3.frac (2367452349061599978132228049023585108184088490353415759874213854974687483022425343361464695940124974155426025390625) (699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649) := rfl
  have hBridge2 : q11EdgeS001G019082F02LogP4 = N3.frac (31580935974834327115213094561643397787443711624969121864293229434008321440407763824462890625) (188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281) := rfl
  have hBridge3 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt4 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge8 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge10 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge9.trans hBridge8
  have hInt11 : (188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31580935974834327115213094561643397787443711624969121864293229434008321440407763824462890625 : Int) * (74964603675715459230625 : Int) * (699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649 : Int) = (2367452349061599978132228049023585108184088490353415759874213854974687483022425343361464695940124974155426025390625 : Int) * 188736042445078316748957788654140321526396886916311947780300678330917892209626472288938934409201281 * 3706497495913078456986529 := rfl
  have hBridge15 : (q11EdgeS001G019082F02LogP4 * (q11EdgeS001G019082F02LogY ^ 2)) = N3.frac (2367452349061599978132228049023585108184088490353415759874213854974687483022425343361464695940124974155426025390625) (699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2367452349061599978132228049023585108184088490353415759874213854974687483022425343361464695940124974155426025390625 : Int) * 699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649 = (2367452349061599978132228049023585108184088490353415759874213854974687483022425343361464695940124974155426025390625 : Int) * 699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649 := rfl
  have hBridge19 : (q11EdgeS001G019082F02LogP4 * (q11EdgeS001G019082F02LogY ^ 2)) = q11EdgeS001G019082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 4 q11EdgeS001G019082F02LogP4 q11EdgeS001G019082F02LogP5 q11EdgeS001G019082F02LogP4_exact hBridge19
theorem q11EdgeS001G019082F02LogP6_exact : (q11EdgeS001G019082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082F02LogP6 := by
  have hBridge1 : q11EdgeS001G019082F02LogP6 = N3.frac (177475127068544416158272103700857529067123651604453468463644582064271729113216312237821035384438745200161551219264279298841953277587890625) (2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321) := rfl
  have hBridge2 : q11EdgeS001G019082F02LogP5 = N3.frac (2367452349061599978132228049023585108184088490353415759874213854974687483022425343361464695940124974155426025390625) (699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649) := rfl
  have hBridge3 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hInt4 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge8 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge10 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge9.trans hBridge8
  have hInt11 : (699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2367452349061599978132228049023585108184088490353415759874213854974687483022425343361464695940124974155426025390625 : Int) * (74964603675715459230625 : Int) * (2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321 : Int) = (177475127068544416158272103700857529067123651604453468463644582064271729113216312237821035384438745200161551219264279298841953277587890625 : Int) * 699549668711227270522324740980828507133613978800954939090122783526599828643559948399301341533655595166664510872477066543649 * 3706497495913078456986529 := rfl
  have hBridge15 : (q11EdgeS001G019082F02LogP5 * (q11EdgeS001G019082F02LogY ^ 2)) = N3.frac (177475127068544416158272103700857529067123651604453468463644582064271729113216312237821035384438745200161551219264279298841953277587890625) (2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177475127068544416158272103700857529067123651604453468463644582064271729113216312237821035384438745200161551219264279298841953277587890625 : Int) * 2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321 = (177475127068544416158272103700857529067123651604453468463644582064271729113216312237821035384438745200161551219264279298841953277587890625 : Int) * 2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321 := rfl
  have hBridge19 : (q11EdgeS001G019082F02LogP5 * (q11EdgeS001G019082F02LogY ^ 2)) = q11EdgeS001G019082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02LogY ^ 2) 5 q11EdgeS001G019082F02LogP5 q11EdgeS001G019082F02LogP6 q11EdgeS001G019082F02LogP5_exact hBridge19
def q11EdgeS001G019082F02LogPositive : QI := ⟨((436968484537 : Rat) / 137438953472), ((1747873938171 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082F02LogPositive_exact : logPos q11EdgeS001G019082F02LogArgument q11EdgeS001G019082F02LogK = q11EdgeS001G019082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082F02LogArgument q11EdgeS001G019082F02LogK q11EdgeS001G019082F02LogDown q11EdgeS001G019082F02LogUp q11EdgeS001G019082F02LogY q11EdgeS001G019082F02LogH0 q11EdgeS001G019082F02LogP6 q11EdgeS001G019082F02LogPositive
    q11EdgeS001G019082F02LogDown_exact q11EdgeS001G019082F02LogUp_exact q11EdgeS001G019082F02LogY_exact q11EdgeS001G019082F02LogH0_exact q11EdgeS001G019082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F02LogDown = N3.frac (825714981201) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082F02LogUp = N3.frac (412857490601) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G019082F02LogY = N3.frac (-273796646575) (1925226608977) := rfl
  have hBridge7 : q11EdgeS001G019082F02LogH0 = N3.frac (69728067509494176855646691946499276067248786001872361979445703338462119207020625153783572074214841498378228922333671026531876) (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251) := rfl
  have hBridge8 : q11EdgeS001G019082F02LogP6 = N3.frac (177475127068544416158272103700857529067123651604453468463644582064271729113216312237821035384438745200161551219264279298841953277587890625) (2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (825714981201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825714981200 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925226608977 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925226608976 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273796646575 : Int) * 1 < (0 : Int) * 1925226608977 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273796646574 rfl
  have hBridge16 : q11EdgeS001G019082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G019082F02LogY) = N3.frac (273796646575) (1925226608977) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273796646575) (1925226608977))
  have hInt18 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273796646575 : Int) * (69728067509494176855646691946499276067248786001872361979445703338462119207020625153783572074214841498378228922333671026531876 : Int) * (133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227 : Int) = (-19091311056254717597566042107943561097877871793552454381146762651363210456550145363966035707244840628351107379922635250273665501143724700 : Int) * 1925226608977 * 69255417202411499781710149357102022206227783901294538969922155569133383035712434891530832811831903921499786576375229587821251 := rfl
  have hBridge22 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogH0) = N3.frac (-19091311056254717597566042107943561097877871793552454381146762651363210456550145363966035707244840628351107379922635250273665501143724700) (133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-19091311056254717597566042107943561097877871793552454381146762651363210456550145363966035707244840628351107379922635250273665501143724700 : Int) * (133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227 : Int) = (-38182622112509435195132084215887122195755743587104908762293525302726420913100290727932071414489681256702214759845270500547331002287449400 : Int) * 1 * 133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogH0)) = N3.frac (-38182622112509435195132084215887122195755743587104908762293525302726420913100290727932071414489681256702214759845270500547331002287449400) (133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4991879828218381728745398008273008948685544376743061322090136038711746687774446845584557355661739966370156347012633875891666161555905767552683044645013456889617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273796646575 : Int) * (177475127068544416158272103700857529067123651604453468463644582064271729113216312237821035384438745200161551219264279298841953277587890625 : Int) * (4991879828218381728745398008273008948685544376743061322090136038711746687774446845584557355661739966370156347012633875891666161555905767552683044645013456889617 : Int) = (48592094641839471310576146439665438410419043890167978000973403871864990550775424803303533373253744374305109872084662210707119088326394557952880859375 : Int) * 1925226608977 * 2592879095344987488658968935179601620701823166012143589123027408386280161873313942601778976524410214418669393086631326490594272720853213506183504321 := rfl
  have hBridge32 : ((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) = N3.frac (48592094641839471310576146439665438410419043890167978000973403871864990550775424803303533373253744374305109872084662210707119088326394557952880859375) (4991879828218381728745398008273008948685544376743061322090136038711746687774446845584557355661739966370156347012633875891666161555905767552683044645013456889617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925226608977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273796646575 : Int) * (-273796646575 : Int) * (3706497495913078456986529 : Int) = (74964603675715459230625 : Int) * 1925226608977 * 1925226608977 := rfl
  have hBridge37 : (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) = N3.frac (74964603675715459230625) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G019082F02LogY ^ 2) = (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogY) := pow_two q11EdgeS001G019082F02LogY
  have hBridge39 : (q11EdgeS001G019082F02LogY ^ 2) = N3.frac (74964603675715459230625) (3706497495913078456986529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3706497495913078456986529 - (74964603675715459230625 : Int) * 1) * (3706497495913078456986529 : Int) = (3631532892237362997755904 : Int) * 1 * 3706497495913078456986529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2)) = N3.frac (3631532892237362997755904) (3706497495913078456986529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4991879828218381728745398008273008948685544376743061322090136038711746687774446845584557355661739966370156347012633875891666161555905767552683044645013456889617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3706497495913078456986529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4890918126954098640449016143098882540085363778647255781711334237195490326710772934329221002196626794846348793515860266449388440455833440221109808448691337428992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3631532892237362997755904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (48592094641839471310576146439665438410419043890167978000973403871864990550775424803303533373253744374305109872084662210707119088326394557952880859375 : Int) * 3706497495913078456986529 * (4890918126954098640449016143098882540085363778647255781711334237195490326710772934329221002196626794846348793515860266449388440455833440221109808448691337428992 : Int) = (48592094641839471310576146439665438410419043890167978000973403871864990550775424803303533373253744374305109872084662210707119088326394557952880859375 : Int) * 4991879828218381728745398008273008948685544376743061322090136038711746687774446845584557355661739966370156347012633875891666161555905767552683044645013456889617 * (3631532892237362997755904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) / ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2))) = N3.frac (48592094641839471310576146439665438410419043890167978000973403871864990550775424803303533373253744374305109872084662210707119088326394557952880859375) (4890918126954098640449016143098882540085363778647255781711334237195490326710772934329221002196626794846348793515860266449388440455833440221109808448691337428992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4890918126954098640449016143098882540085363778647255781711334237195490326710772934329221002196626794846348793515860266449388440455833440221109808448691337428992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2445459063477049320224508071549441270042681889323627890855667118597745163355386467164610501098313397423174396757930133224694220227916720110554904224345668714496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (48592094641839471310576146439665438410419043890167978000973403871864990550775424803303533373253744374305109872084662210707119088326394557952880859375 : Int) * (2445459063477049320224508071549441270042681889323627890855667118597745163355386467164610501098313397423174396757930133224694220227916720110554904224345668714496 : Int) = (48592094641839471310576146439665438410419043890167978000973403871864990550775424803303533373253744374305109872084662210707119088326394557952880859375 : Int) * 1 * 4890918126954098640449016143098882540085363778647255781711334237195490326710772934329221002196626794846348793515860266449388440455833440221109808448691337428992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) / ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2)))) = N3.frac (48592094641839471310576146439665438410419043890167978000973403871864990550775424803303533373253744374305109872084662210707119088326394557952880859375) (2445459063477049320224508071549441270042681889323627890855667118597745163355386467164610501098313397423174396757930133224694220227916720110554904224345668714496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G019082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G019082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G019082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G019082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((412857490601 : Int) * 1099511627776 - (825714981201 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G019082F02LogUp - q11EdgeS001G019082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825714981201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (825714981201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (825714981201 : Int) = (1 : Int) * 1099511627776 * (825714981201 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G019082F02LogUp - q11EdgeS001G019082F02LogDown) / q11EdgeS001G019082F02LogDown) = N3.frac (1) (825714981201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2445459063477049320224508071549441270042681889323627890855667118597745163355386467164610501098313397423174396757930133224694220227916720110554904224345668714496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (666943380948286178243047655877120346375276878906443970233363759617566862733287218317621045754085472024502108206708218152189332789431832757424064788457909649408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-38182622112509435195132084215887122195755743587104908762293525302726420913100290727932071414489681256702214759845270500547331002287449400 : Int) * 2445459063477049320224508071549441270042681889323627890855667118597745163355386467164610501098313397423174396757930133224694220227916720110554904224345668714496 - (48592094641839471310576146439665438410419043890167978000973403871864990550775424803303533373253744374305109872084662210707119088326394557952880859375 : Int) * 133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227) * (666943380948286178243047655877120346375276878906443970233363759617566862733287218317621045754085472024502108206708218152189332789431832757424064788457909649408 : Int) = (-190993730197064621153381439322355858994827118133565092436970395919248608130293179189739047709525857757551369442014276116595646368388282773931106696277705731975 : Int) * 133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227 * 2445459063477049320224508071549441270042681889323627890855667118597745163355386467164610501098313397423174396757930133224694220227916720110554904224345668714496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) / ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2))))) = N3.frac (-190993730197064621153381439322355858994827118133565092436970395919248608130293179189739047709525857757551369442014276116595646368388282773931106696277705731975) (666943380948286178243047655877120346375276878906443970233363759617566862733287218317621045754085472024502108206708218152189332789431832757424064788457909649408) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G019082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (666943380948286178243047655877120346375276878906443970233363759617566862733287218317621045754085472024502108206708218152189332789431832757424064788457909649408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (63604677290753000091843381488525423657920539751667401336037040673977552674607011634599785399826571657610140629454442801684315947478469157926947096677580800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-190993730197064621153381439322355858994827118133565092436970395919248608130293179189739047709525857757551369442014276116595646368388282773931106696277705731975 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 666943380948286178243047655877120346375276878906443970233363759617566862733287218317621045754085472024502108206708218152189332789431832757424064788457909649408) * (63604677290753000091843381488525423657920539751667401336037040673977552674607011634599785399826571657610140629454442801684315947478469157926947096677580800000000000000000000 : Int) = (202222432164196578912819746191278913455425099176664700348940259083156316668863000016609211176672789339716318628194872692522890941459152254104177729600224369831973427943607593 : Int) * 666943380948286178243047655877120346375276878906443970233363759617566862733287218317621045754085472024502108206708218152189332789431832757424064788457909649408 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) / ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2))))) + ((q11EdgeS001G019082F02LogK : Rat) * L2.lo)) = N3.frac (202222432164196578912819746191278913455425099176664700348940259083156316668863000016609211176672789339716318628194872692522890941459152254104177729600224369831973427943607593) (63604677290753000091843381488525423657920539751667401336037040673977552674607011634599785399826571657610140629454442801684315947478469157926947096677580800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2445459063477049320224508071549441270042681889323627890855667118597745163355386467164610501098313397423174396757930133224694220227916720110554904224345668714496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-38182622112509435195132084215887122195755743587104908762293525302726420913100290727932071414489681256702214759845270500547331002287449400 : Int) * 2445459063477049320224508071549441270042681889323627890855667118597745163355386467164610501098313397423174396757930133224694220227916720110554904224345668714496 + (48592094641839471310576146439665438410419043890167978000973403871864990550775424803303533373253744374305109872084662210707119088326394557952880859375 : Int) * 133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227) * (7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488 : Int) = (-2100931031876158264836159004682457570305105669006701753465666487105894266202035027782476975984963235093542597616326378050044136788028395983283806311337477895475 : Int) * 133332372013886083751690606572677722843925268571130836941551810164024918512452709115533802070763862310130702514464107679700944480347970227 * 2445459063477049320224508071549441270042681889323627890855667118597745163355386467164610501098313397423174396757930133224694220227916720110554904224345668714496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) / ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2))))) = N3.frac (-2100931031876158264836159004682457570305105669006701753465666487105894266202035027782476975984963235093542597616326378050044136788028395983283806311337477895475) (7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825714981201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2100931031876158264836159004682457570305105669006701753465666487105894266202035027782476975984963235093542597616326378050044136788028395983283806311337477895475 : Int) * 825714981201 + (1 : Int) * 7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488) * (7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488 : Int) = (-2100931031867273386448993969820563315527853930370872829099609393762459425949617671436449543577336471217059217386730708689014267259589891262164291209083759457587 : Int) * 7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488 * 825714981201 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) / ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2))))) + ((q11EdgeS001G019082F02LogUp - q11EdgeS001G019082F02LogDown) / q11EdgeS001G019082F02LogDown)) = N3.frac (-2100931031867273386448993969820563315527853930370872829099609393762459425949617671436449543577336471217059217386730708689014267259589891262164291209083759457587) (7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G019082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (699651450198283001010277196373779660237125937268341414696407447413753079420677127980597639398092288233711546923998870818527475422263160737196418063453388800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2100931031867273386448993969820563315527853930370872829099609393762459425949617671436449543577336471217059217386730708689014267259589891262164291209083759457587 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488) * (699651450198283001010277196373779660237125937268341414696407447413753079420677127980597639398092288233711546923998870818527475422263160737196418063453388800000000000000000000 : Int) = (2224446753834814315660921130058938927489905658487446302261128150139894356885634241869488561892010870374540008678292120044967897114325723170223040115609272953615071694669606717 : Int) * 7336377190431147960673524214648323810128045667970883672567001355793235490066159401493831503294940192269523190273790399674082660683750160331664712673037006143488 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) / ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2))))) + ((q11EdgeS001G019082F02LogUp - q11EdgeS001G019082F02LogDown) / q11EdgeS001G019082F02LogDown)) + ((q11EdgeS001G019082F02LogK : Rat) * L2.hi)) = N3.frac (2224446753834814315660921130058938927489905658487446302261128150139894356885634241869488561892010870374540008678292120044967897114325723170223040115609272953615071694669606717) (699651450198283001010277196373779660237125937268341414696407447413753079420677127980597639398092288233711546923998870818527475422263160737196418063453388800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (63604677290753000091843381488525423657920539751667401336037040673977552674607011634599785399826571657610140629454442801684315947478469157926947096677580800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495747876296 : Int) * 63604677290753000091843381488525423657920539751667401336037040673977552674607011634599785399826571657610140629454442801684315947478469157926947096677580800000000000000000000 ≤ (202222432164196578912819746191278913455425099176664700348940259083156316668863000016609211176672789339716318628194872692522890941459152254104177729600224369831973427943607593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35299997932681738492145343819676797371476629837981472250768811005143475357545451597745807836716188827542713622983997975733984514843285033354595573832214568654628913223303168 rfl
  have hInt115 : (202222432164196578912819746191278913455425099176664700348940259083156316668863000016609211176672789339716318628194872692522890941459152254104177729600224369831973427943607593 : Int) * 1099511627776 < ((3495747876296 : Int)+1) * 63604677290753000091843381488525423657920539751667401336037040673977552674607011634599785399826571657610140629454442801684315947478469157926947096677580800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28304679358071261599698037668848626286443909913685929085268229668834077317061560036853977563110382830067427006470444825950331432635184124572351522845366231345371086776696831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) / ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2))))) + ((q11EdgeS001G019082F02LogK : Rat) * L2.lo))) = N3.frac (3495747876296) 1099511627776 := root129_rdn_cert (3495747876296 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (699651450198283001010277196373779660237125937268341414696407447413753079420677127980597639398092288233711546923998870818527475422263160737196418063453388800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495747876342 : Int)-1) * 699651450198283001010277196373779660237125937268341414696407447413753079420677127980597639398092288233711546923998870818527475422263160737196418063453388800000000000000000000 < (2224446753834814315660921130058938927489905658487446302261128150139894356885634241869488561892010870374540008678292120044967897114325723170223040115609272953615071694669606717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407134284850014243277669654404288681031546784219180231767006314619198445679794256619364335670617685167111634927232269699452672467583518983703248989404441933122143922413371391 rfl
  have hInt119 : (2224446753834814315660921130058938927489905658487446302261128150139894356885634241869488561892010870374540008678292120044967897114325723170223040115609272953615071694669606717 : Int) * 1099511627776 ≤ (3495747876342 : Int) * 699651450198283001010277196373779660237125937268341414696407447413753079420677127980597639398092288233711546923998870818527475422263160737196418063453388800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292517165348268757732607541969490979205579153049161182929401132794554633740882871361233303727474603066599911996766601119074802954679641753493169074048946866877856077586628608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) / ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2))))) + ((q11EdgeS001G019082F02LogUp - q11EdgeS001G019082F02LogDown) / q11EdgeS001G019082F02LogDown)) + ((q11EdgeS001G019082F02LogK : Rat) * L2.hi))) = N3.frac (3495747876342) 1099511627776 := root129_rup_cert (3495747876342 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G019082F02LogPositive.lo = N3.frac (436968484537) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G019082F02LogPositive.hi = N3.frac (1747873938171) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495747876296 : Int) * 137438953472 = (436968484537 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) / ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2))))) + ((q11EdgeS001G019082F02LogK : Rat) * L2.lo))) = q11EdgeS001G019082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495747876342 : Int) * 549755813888 = (1747873938171 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G019082F02LogY * q11EdgeS001G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F02LogY) * q11EdgeS001G019082F02LogP6) / ((1 : Rat) - (q11EdgeS001G019082F02LogY ^ 2))))) + ((q11EdgeS001G019082F02LogUp - q11EdgeS001G019082F02LogDown) / q11EdgeS001G019082F02LogDown)) + ((q11EdgeS001G019082F02LogK : Rat) * L2.hi))) = q11EdgeS001G019082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G019082F02LogValue : QI := ⟨((436968484537 : Rat) / 137438953472), ((1747873938171 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082F02LogValue_exact : logI q11EdgeS001G019082F02LogArgument = q11EdgeS001G019082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082F02LogArgument q11EdgeS001G019082F02LogK q11EdgeS001G019082F02LogPositive q11EdgeS001G019082F02LogValue q11EdgeS001G019082F02LogK_exact q11EdgeS001G019082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F02LogArgument = N3.frac (2356622088237692405226069604443391191625961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (2356622088237692405226069604443391191625961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2356622088237692405226069604443391191625960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082F02LogPositive.lo = N3.frac (436968484537) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G019082F02LogPositive.hi = N3.frac (1747873938171) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G019082F02LogValue.lo = N3.frac (436968484537) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G019082F02LogValue.hi = N3.frac (1747873938171) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (436968484537 : Int) * 137438953472 = (436968484537 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G019082F02LogPositive.lo = q11EdgeS001G019082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1747873938171 : Int) * 549755813888 = (1747873938171 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G019082F02LogPositive.hi = q11EdgeS001G019082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082F02AtanMagnitude : Rat := ((1534781432934781687469 : Rat) / 32680902012500000000)
def q11EdgeS001G019082F02AtanReduced : Rat := ((32680902012500000000 : Rat) / 1534781432934781687469)
def q11EdgeS001G019082F02AtanRatio : Rat := ((32680902012500000000 : Rat) / 1534781432934781687469)
def q11EdgeS001G019082F02AtanDown : Rat := ((23412474895 : Rat) / 1099511627776)
def q11EdgeS001G019082F02AtanUp : Rat := ((1463279681 : Rat) / 68719476736)
def q11EdgeS001G019082F02AtanIndex : Nat := 0
theorem q11EdgeS001G019082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082F02AtanArgument = q11EdgeS001G019082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082F02AtanArgument = N3.frac (1534781432934781687469) (32680902012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (0 : Int) * 32680902012500000000 ≤ (1534781432934781687469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534781432934781687469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082F02AtanMagnitude = N3.frac (1534781432934781687469) (32680902012500000000) := rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1534781432934781687469 : Int) * 32680902012500000000 = (1534781432934781687469 : Int) * 32680902012500000000 := rfl
  have hBridge11 : q11EdgeS001G019082F02AtanArgument = q11EdgeS001G019082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082F02AtanMagnitude = q11EdgeS001G019082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G019082F02AtanMagnitude = N3.frac (1534781432934781687469) (32680902012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (1 : Int) * 32680902012500000000 < (1534781432934781687469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1502100530922281687468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1534781432934781687469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1534781432934781687469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32680902012500000000 * (1534781432934781687469 : Int) = (32680902012500000000 : Int) * 1 * (1534781432934781687469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082F02AtanMagnitude) = N3.frac (32680902012500000000) (1534781432934781687469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082F02AtanReduced = N3.frac (32680902012500000000) (1534781432934781687469) := rfl
  have hInt14 : (1534781432934781687469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1534781432934781687469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32680902012500000000 : Int) * 1534781432934781687469 = (32680902012500000000 : Int) * 1534781432934781687469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082F02AtanMagnitude) = q11EdgeS001G019082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082F02AtanIndex_exact : atIdx q11EdgeS001G019082F02AtanReduced = q11EdgeS001G019082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G019082F02AtanReduced = N3.frac (32680902012500000000) (1534781432934781687469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1534781432934781687469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1534781432934781687468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32680902012500000000 : Int) * 8 < (1 : Int) * 1534781432934781687469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273334216834781687468 rfl
  have hBridge13 : q11EdgeS001G019082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082F02AtanIndex]
theorem q11EdgeS001G019082F02AtanRatio_exact : (q11EdgeS001G019082F02AtanReduced - (q11EdgeS001G019082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082F02AtanReduced * ((q11EdgeS001G019082F02AtanIndex : Rat) / 4)) = q11EdgeS001G019082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G019082F02AtanReduced = N3.frac (32680902012500000000) (1534781432934781687469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1534781432934781687469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1534781432934781687469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32680902012500000000 : Int) * 1 - (0 : Int) * 1534781432934781687469) * (1534781432934781687469 : Int) = (32680902012500000000 : Int) * 1534781432934781687469 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082F02AtanReduced - ((q11EdgeS001G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (32680902012500000000) (1534781432934781687469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1534781432934781687469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32680902012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1534781432934781687469 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082F02AtanReduced * ((q11EdgeS001G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082F02AtanReduced * ((q11EdgeS001G019082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1534781432934781687469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1534781432934781687469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32680902012500000000 : Int) * 1 * (1534781432934781687469 : Int) = (32680902012500000000 : Int) * 1534781432934781687469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082F02AtanReduced - ((q11EdgeS001G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082F02AtanReduced * ((q11EdgeS001G019082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32680902012500000000) (1534781432934781687469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082F02AtanRatio = N3.frac (32680902012500000000) (1534781432934781687469) := rfl
  have hInt35 : (1534781432934781687469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1534781432934781687469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32680902012500000000 : Int) * 1534781432934781687469 = (32680902012500000000 : Int) * 1534781432934781687469 := rfl
  have hBridge38 : ((q11EdgeS001G019082F02AtanReduced - ((q11EdgeS001G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082F02AtanReduced * ((q11EdgeS001G019082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082F02AtanDown_exact : rdn q11EdgeS001G019082F02AtanRatio = q11EdgeS001G019082F02AtanDown := by
  have hBridge1 : q11EdgeS001G019082F02AtanRatio = N3.frac (32680902012500000000) (1534781432934781687469) := rfl
  have hInt2 : 0 < (1534781432934781687469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23412474895 : Int) * 1534781432934781687469 ≤ (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1054126869026301409245 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 < ((23412474895 : Int)+1) * 1534781432934781687469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480654563908480278223 rfl
  have hBridge5 : (rdn q11EdgeS001G019082F02AtanRatio) = N3.frac (23412474895) 1099511627776 := root129_rdn_cert (23412474895 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23412474895 : Int) * 1099511627776 = (23412474895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082F02AtanRatio) = q11EdgeS001G019082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082F02AtanUp_exact : rup q11EdgeS001G019082F02AtanRatio = q11EdgeS001G019082F02AtanUp := by
  have hBridge1 : q11EdgeS001G019082F02AtanRatio = N3.frac (32680902012500000000) (1534781432934781687469) := rfl
  have hInt2 : 0 < (1534781432934781687469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23412474896 : Int)-1) * 1534781432934781687469 < (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054126869026301409244 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 ≤ (23412474896 : Int) * 1534781432934781687469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480654563908480278224 rfl
  have hBridge5 : (rup q11EdgeS001G019082F02AtanRatio) = N3.frac (23412474896) 1099511627776 := root129_rup_cert (23412474896 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082F02AtanUp = N3.frac (1463279681) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23412474896 : Int) * 68719476736 = (1463279681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082F02AtanRatio) = q11EdgeS001G019082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082F02AtanH0 : Rat := ((1789228777700143492924528942390939456719577440476595437513234365889544961413008395433757731271719594220542206380798678133793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G019082F02AtanH1 : Rat := ((493278816515365964543592507452406008675214446597421438898065582597452895324101994218912365015884991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G019082F02AtanH2 : Rat := ((1224028604589399536940202521546157583352997310771851850795158202236675409893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G019082F02AtanH3 : Rat := ((144637655788196074521105264728571921923548428483199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G019082F02AtanH4 : Rat := ((13293250719934539874418711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G019082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082F02AtanP1 : Rat := ((548143980709005261025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G019082F02AtanP2 : Rat := ((300461823587514331741053219161128384050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G019082F02AtanP3 : Rat := ((164696340032346997768294341649787054084230470454849824939390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G019082F02AtanP4 : Rat := ((90277307433534583652260318339478664148643144729049410385680186570515704882562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G019082F02AtanP5 : Rat := ((49484962664308318072340267211404350927052229788624207653656602584526555728432642376615556738556650390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G019082F02AtanP6 : Rat := ((27124884420050464285898820489481018293311089590066398822713578617075274983831808024516304822951050962081797779454746337890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G019082F02AtanH6_exact : hsum (-q11EdgeS001G019082F02AtanDown ^ 2) 6 0 = q11EdgeS001G019082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge8 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (-548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082F02AtanH5_exact : hsum (-q11EdgeS001G019082F02AtanDown ^ 2) 5 1 = q11EdgeS001G019082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge8 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (-548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-548143980709005261025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH6)) = q11EdgeS001G019082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F02AtanDown ^ 2) 5 0 q11EdgeS001G019082F02AtanH6 q11EdgeS001G019082F02AtanH5 q11EdgeS001G019082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e25cd8fe98ccb495 : q11EdgeS001G019082F02AtanH4 = N3.frac (13293250719934539874418711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanH4_exact : hsum (-q11EdgeS001G019082F02AtanDown ^ 2) 4 2 = q11EdgeS001G019082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge8 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (-548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F02AtanH4 = N3.frac (13293250719934539874418711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e25cd8fe98ccb495
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-548143980709005261025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-548143980709005261025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH5) = N3.frac (-548143980709005261025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-548143980709005261025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293250719934539874418711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH5)) = N3.frac (13293250719934539874418711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293250719934539874418711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293250719934539874418711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH5)) = q11EdgeS001G019082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F02AtanDown ^ 2) 4 1 q11EdgeS001G019082F02AtanH5 q11EdgeS001G019082F02AtanH4 q11EdgeS001G019082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_08ca11e7b4e39059 : q11EdgeS001G019082F02AtanH3 = N3.frac (144637655788196074521105264728571921923548428483199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanH3_exact : hsum (-q11EdgeS001G019082F02AtanDown ^ 2) 3 3 = q11EdgeS001G019082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge8 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (-548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F02AtanH3 = N3.frac (144637655788196074521105264728571921923548428483199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08ca11e7b4e39059
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F02AtanH4 = N3.frac (13293250719934539874418711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e25cd8fe98ccb495
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-548143980709005261025 : Int) * (13293250719934539874418711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7286615366187768722790530048585288912699038775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH4) = N3.frac (-7286615366187768722790530048585288912699038775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7286615366187768722790530048585288912699038775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144637655788196074521105264728571921923548428483199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH4)) = N3.frac (144637655788196074521105264728571921923548428483199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144637655788196074521105264728571921923548428483199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144637655788196074521105264728571921923548428483199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH4)) = q11EdgeS001G019082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F02AtanDown ^ 2) 3 2 q11EdgeS001G019082F02AtanH4 q11EdgeS001G019082F02AtanH3 q11EdgeS001G019082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9f7374f059ceaed6 : q11EdgeS001G019082F02AtanH2 = N3.frac (1224028604589399536940202521546157583352997310771851850795158202236675409893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanH2_exact : hsum (-q11EdgeS001G019082F02AtanDown ^ 2) 2 4 = q11EdgeS001G019082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge8 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (-548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F02AtanH2 = N3.frac (1224028604589399536940202521546157583352997310771851850795158202236675409893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f7374f059ceaed6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F02AtanH3 = N3.frac (144637655788196074521105264728571921923548428483199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08ca11e7b4e39059
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-548143980709005261025 : Int) * (144637655788196074521105264728571921923548428483199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-79282260404160692204529293736989623089805952590417436622979051822018975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH3) = N3.frac (-79282260404160692204529293736989623089805952590417436622979051822018975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-79282260404160692204529293736989623089805952590417436622979051822018975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224028604589399536940202521546157583352997310771851850795158202236675409893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH3)) = N3.frac (1224028604589399536940202521546157583352997310771851850795158202236675409893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224028604589399536940202521546157583352997310771851850795158202236675409893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224028604589399536940202521546157583352997310771851850795158202236675409893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH3)) = q11EdgeS001G019082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F02AtanDown ^ 2) 2 3 q11EdgeS001G019082F02AtanH3 q11EdgeS001G019082F02AtanH2 q11EdgeS001G019082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_598b2356029ac557 : q11EdgeS001G019082F02AtanH1 = N3.frac (493278816515365964543592507452406008675214446597421438898065582597452895324101994218912365015884991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanH1_exact : hsum (-q11EdgeS001G019082F02AtanDown ^ 2) 1 5 = q11EdgeS001G019082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge8 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (-548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F02AtanH1 = N3.frac (493278816515365964543592507452406008675214446597421438898065582597452895324101994218912365015884991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_598b2356029ac557
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F02AtanH2 = N3.frac (1224028604589399536940202521546157583352997310771851850795158202236675409893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f7374f059ceaed6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-548143980709005261025 : Int) * (1224028604589399536940202521546157583352997310771851850795158202236675409893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-134188782364264489657506672760529798010298066965350959701028809479861331225972836391877066464065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH2) = N3.frac (-134188782364264489657506672760529798010298066965350959701028809479861331225972836391877066464065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-134188782364264489657506672760529798010298066965350959701028809479861331225972836391877066464065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493278816515365964543592507452406008675214446597421438898065582597452895324101994218912365015884991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH2)) = N3.frac (493278816515365964543592507452406008675214446597421438898065582597452895324101994218912365015884991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493278816515365964543592507452406008675214446597421438898065582597452895324101994218912365015884991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493278816515365964543592507452406008675214446597421438898065582597452895324101994218912365015884991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH2)) = q11EdgeS001G019082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F02AtanDown ^ 2) 1 4 q11EdgeS001G019082F02AtanH2 q11EdgeS001G019082F02AtanH1 q11EdgeS001G019082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ee60f7647bf82f1 : q11EdgeS001G019082F02AtanH0 = N3.frac (1789228777700143492924528942390939456719577440476595437513234365889544961413008395433757731271719594220542206380798678133793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanH0_exact : hsum (-q11EdgeS001G019082F02AtanDown ^ 2) 0 6 = q11EdgeS001G019082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge8 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (-548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F02AtanH0 = N3.frac (1789228777700143492924528942390939456719577440476595437513234365889544961413008395433757731271719594220542206380798678133793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ee60f7647bf82f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F02AtanH1 = N3.frac (493278816515365964543592507452406008675214446597421438898065582597452895324101994218912365015884991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_598b2356029ac557
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-548143980709005261025 : Int) * (493278816515365964543592507452406008675214446597421438898065582597452895324101994218912365015884991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-270387814084159707023043807147772190908673954056456878412568193123840644662552444586498551415922964538691796315334775775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH1) = N3.frac (-270387814084159707023043807147772190908673954056456878412568193123840644662552444586498551415922964538691796315334775775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-270387814084159707023043807147772190908673954056456878412568193123840644662552444586498551415922964538691796315334775775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789228777700143492924528942390939456719577440476595437513234365889544961413008395433757731271719594220542206380798678133793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH1)) = N3.frac (1789228777700143492924528942390939456719577440476595437513234365889544961413008395433757731271719594220542206380798678133793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789228777700143492924528942390939456719577440476595437513234365889544961413008395433757731271719594220542206380798678133793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789228777700143492924528942390939456719577440476595437513234365889544961413008395433757731271719594220542206380798678133793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082F02AtanDown ^ 2)) * q11EdgeS001G019082F02AtanH1)) = q11EdgeS001G019082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F02AtanDown ^ 2) 0 5 q11EdgeS001G019082F02AtanH1 q11EdgeS001G019082F02AtanH0 q11EdgeS001G019082F02AtanH1_exact hBridge33
theorem q11EdgeS001G019082F02AtanP0_exact : (q11EdgeS001G019082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G019082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7edec96e784110fd : q11EdgeS001G019082F02AtanP1 = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanP1_exact : (q11EdgeS001G019082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G019082F02AtanP1 = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7edec96e784110fd
  have hBridge2 : q11EdgeS001G019082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge10 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (548143980709005261025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F02AtanP0 * (q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (548143980709005261025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (548143980709005261025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F02AtanP0 * (q11EdgeS001G019082F02AtanDown ^ 2)) = q11EdgeS001G019082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02AtanDown ^ 2) 0 q11EdgeS001G019082F02AtanP0 q11EdgeS001G019082F02AtanP1 q11EdgeS001G019082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e2d755133d348c4e : q11EdgeS001G019082F02AtanP2 = N3.frac (300461823587514331741053219161128384050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanP2_exact : (q11EdgeS001G019082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G019082F02AtanP2 = N3.frac (300461823587514331741053219161128384050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2d755133d348c4e
  have hBridge2 : q11EdgeS001G019082F02AtanP1 = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7edec96e784110fd
  have hBridge3 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge10 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (548143980709005261025 : Int) * (548143980709005261025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (300461823587514331741053219161128384050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F02AtanP1 * (q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (300461823587514331741053219161128384050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300461823587514331741053219161128384050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (300461823587514331741053219161128384050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F02AtanP1 * (q11EdgeS001G019082F02AtanDown ^ 2)) = q11EdgeS001G019082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02AtanDown ^ 2) 1 q11EdgeS001G019082F02AtanP1 q11EdgeS001G019082F02AtanP2 q11EdgeS001G019082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d30855d5291fe84e : q11EdgeS001G019082F02AtanP3 = N3.frac (164696340032346997768294341649787054084230470454849824939390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanP3_exact : (q11EdgeS001G019082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G019082F02AtanP3 = N3.frac (164696340032346997768294341649787054084230470454849824939390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d30855d5291fe84e
  have hBridge2 : q11EdgeS001G019082F02AtanP2 = N3.frac (300461823587514331741053219161128384050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2d755133d348c4e
  have hBridge3 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge10 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (300461823587514331741053219161128384050625 : Int) * (548143980709005261025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (164696340032346997768294341649787054084230470454849824939390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F02AtanP2 * (q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (164696340032346997768294341649787054084230470454849824939390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164696340032346997768294341649787054084230470454849824939390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (164696340032346997768294341649787054084230470454849824939390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F02AtanP2 * (q11EdgeS001G019082F02AtanDown ^ 2)) = q11EdgeS001G019082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02AtanDown ^ 2) 2 q11EdgeS001G019082F02AtanP2 q11EdgeS001G019082F02AtanP3 q11EdgeS001G019082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_57ad25c8eea292de : q11EdgeS001G019082F02AtanP4 = N3.frac (90277307433534583652260318339478664148643144729049410385680186570515704882562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanP4_exact : (q11EdgeS001G019082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G019082F02AtanP4 = N3.frac (90277307433534583652260318339478664148643144729049410385680186570515704882562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57ad25c8eea292de
  have hBridge2 : q11EdgeS001G019082F02AtanP3 = N3.frac (164696340032346997768294341649787054084230470454849824939390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d30855d5291fe84e
  have hBridge3 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge10 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164696340032346997768294341649787054084230470454849824939390625 : Int) * (548143980709005261025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (90277307433534583652260318339478664148643144729049410385680186570515704882562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F02AtanP3 * (q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (90277307433534583652260318339478664148643144729049410385680186570515704882562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90277307433534583652260318339478664148643144729049410385680186570515704882562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (90277307433534583652260318339478664148643144729049410385680186570515704882562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F02AtanP3 * (q11EdgeS001G019082F02AtanDown ^ 2)) = q11EdgeS001G019082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02AtanDown ^ 2) 3 q11EdgeS001G019082F02AtanP3 q11EdgeS001G019082F02AtanP4 q11EdgeS001G019082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b59e0c57a027af48 : q11EdgeS001G019082F02AtanP5 = N3.frac (49484962664308318072340267211404350927052229788624207653656602584526555728432642376615556738556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanP5_exact : (q11EdgeS001G019082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G019082F02AtanP5 = N3.frac (49484962664308318072340267211404350927052229788624207653656602584526555728432642376615556738556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b59e0c57a027af48
  have hBridge2 : q11EdgeS001G019082F02AtanP4 = N3.frac (90277307433534583652260318339478664148643144729049410385680186570515704882562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57ad25c8eea292de
  have hBridge3 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge10 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90277307433534583652260318339478664148643144729049410385680186570515704882562890625 : Int) * (548143980709005261025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (49484962664308318072340267211404350927052229788624207653656602584526555728432642376615556738556650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F02AtanP4 * (q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (49484962664308318072340267211404350927052229788624207653656602584526555728432642376615556738556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49484962664308318072340267211404350927052229788624207653656602584526555728432642376615556738556650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (49484962664308318072340267211404350927052229788624207653656602584526555728432642376615556738556650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F02AtanP4 * (q11EdgeS001G019082F02AtanDown ^ 2)) = q11EdgeS001G019082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02AtanDown ^ 2) 4 q11EdgeS001G019082F02AtanP4 q11EdgeS001G019082F02AtanP5 q11EdgeS001G019082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e53d6fd8ee72c2df : q11EdgeS001G019082F02AtanP6 = N3.frac (27124884420050464285898820489481018293311089590066398822713578617075274983831808024516304822951050962081797779454746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanP6_exact : (q11EdgeS001G019082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G019082F02AtanP6 = N3.frac (27124884420050464285898820489481018293311089590066398822713578617075274983831808024516304822951050962081797779454746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e53d6fd8ee72c2df
  have hBridge2 : q11EdgeS001G019082F02AtanP5 = N3.frac (49484962664308318072340267211404350927052229788624207653656602584526555728432642376615556738556650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b59e0c57a027af48
  have hBridge3 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23412474895 : Int) * (23412474895 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (548143980709005261025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F02AtanDown ^ 2) = (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanDown) := pow_two q11EdgeS001G019082F02AtanDown
  have hBridge10 : (q11EdgeS001G019082F02AtanDown ^ 2) = N3.frac (548143980709005261025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49484962664308318072340267211404350927052229788624207653656602584526555728432642376615556738556650390625 : Int) * (548143980709005261025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27124884420050464285898820489481018293311089590066398822713578617075274983831808024516304822951050962081797779454746337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F02AtanP5 * (q11EdgeS001G019082F02AtanDown ^ 2)) = N3.frac (27124884420050464285898820489481018293311089590066398822713578617075274983831808024516304822951050962081797779454746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27124884420050464285898820489481018293311089590066398822713578617075274983831808024516304822951050962081797779454746337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27124884420050464285898820489481018293311089590066398822713578617075274983831808024516304822951050962081797779454746337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F02AtanP5 * (q11EdgeS001G019082F02AtanDown ^ 2)) = q11EdgeS001G019082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F02AtanDown ^ 2) 5 q11EdgeS001G019082F02AtanP5 q11EdgeS001G019082F02AtanP6 q11EdgeS001G019082F02AtanP5_exact hBridge19
def q11EdgeS001G019082F02AtanSeries : QI := ⟨((658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805 : Rat) / (9009 * 2 ^ 520)), ((658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G019082F02AtanShifted : QI := ⟨((658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805 : Rat) / (9009 * 2 ^ 520)), ((658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G019082F02AtanPositive : QI := ⟨((4569489538883234914457977519706466072920807389311113468816139502466223262932560468406214736042195520426271463530432361773733661133988524826490046417811033658815258635149905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4569489538885917012164323018116602406311681079203366089373276614071558588301636822853267561170699417594899059904295544449380582856570634136420283821290870351587427610234843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G019082F02AtanValue : QI := ⟨((1703699888835 : Rat) / 1099511627776), ((1703699888837 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c36f553a43cf98ee : q11EdgeS001G019082F02AtanSeries.lo = N3.frac (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_793ccd3fc9b5be66 : q11EdgeS001G019082F02AtanSeries.hi = N3.frac (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanSeries_exact : atser q11EdgeS001G019082F02AtanRatio = q11EdgeS001G019082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082F02AtanRatio q11EdgeS001G019082F02AtanDown q11EdgeS001G019082F02AtanUp q11EdgeS001G019082F02AtanH0 q11EdgeS001G019082F02AtanP6 q11EdgeS001G019082F02AtanSeries
    q11EdgeS001G019082F02AtanDown_exact q11EdgeS001G019082F02AtanUp_exact q11EdgeS001G019082F02AtanH0_exact q11EdgeS001G019082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F02AtanDown = N3.frac (23412474895) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082F02AtanUp = N3.frac (1463279681) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G019082F02AtanH0 = N3.frac (1789228777700143492924528942390939456719577440476595437513234365889544961413008395433757731271719594220542206380798678133793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ee60f7647bf82f1
  have hBridge7 : q11EdgeS001G019082F02AtanP6 = N3.frac (27124884420050464285898820489481018293311089590066398822713578617075274983831808024516304822951050962081797779454746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e53d6fd8ee72c2df
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23412474895 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23412474895 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (23412474895 : Int) * (1789228777700143492924528942390939456719577440476595437513234365889544961413008395433757731271719594220542206380798678133793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (41890273839316145365993143993428771305912045880166647515850140821640215752055802784517085518911291423168031500178357861856614063626735 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanH0) = N3.frac (41890273839316145365993143993428771305912045880166647515850140821640215752055802784517085518911291423168031500178357861856614063626735) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23412474895 : Int) * (27124884420050464285898820489481018293311089590066398822713578617075274983831808024516304822951050962081797779454746337890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (635060675514208129726700237220085952371181631452525403819839215147883693884183736276447531185508900463605687447950995424457445068359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanP6) = N3.frac (635060675514208129726700237220085952371181631452525403819839215147883693884183736276447531185508900463605687447950995424457445068359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (635060675514208129726700237220085952371181631452525403819839215147883693884183736276447531185508900463605687447950995424457445068359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (635060675514208129726700237220085952371181631452525403819839215147883693884183736276447531185508900463605687447950995424457445068359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanP6) / (13 : Rat)) = N3.frac (635060675514208129726700237220085952371181631452525403819839215147883693884183736276447531185508900463605687447950995424457445068359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((41890273839316145365993143993428771305912045880166647515850140821640215752055802784517085518911291423168031500178357861856614063626735 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (635060675514208129726700237220085952371181631452525403819839215147883693884183736276447531185508900463605687447950995424457445068359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanH0) - ((q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanP6) / (13 : Rat))) = N3.frac (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((41890273839316145365993143993428771305912045880166647515850140821640215752055802784517085518911291423168031500178357861856614063626735 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (635060675514208129726700237220085952371181631452525403819839215147883693884183736276447531185508900463605687447950995424457445068359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (658349037255994888369991972815385606513181958811577357286686807467817023555765208981265681357238220997508018398004290033582792821811478449687512324145694846555 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanH0) + ((q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanP6) / (13 : Rat))) = N3.frac (658349037255994888369991972815385606513181958811577357286686807467817023555765208981265681357238220997508018398004290033582792821811478449687512324145694846555) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1463279681 : Int) * 1099511627776 - (23412474895 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G019082F02AtanUp - q11EdgeS001G019082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((658349037255994888369991972815385606513181958811577357286686807467817023555765208981265681357238220997508018398004290033582792821811478449687512324145694846555 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanH0) + ((q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G019082F02AtanUp - q11EdgeS001G019082F02AtanDown)) = N3.frac (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082F02AtanSeries.lo = N3.frac (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36f553a43cf98ee
  have hBridge52 : q11EdgeS001G019082F02AtanSeries.hi = N3.frac (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_793ccd3fc9b5be66
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanH0) - ((q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanP6) / (13 : Rat))) = q11EdgeS001G019082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanH0) + ((q11EdgeS001G019082F02AtanDown * q11EdgeS001G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G019082F02AtanUp - q11EdgeS001G019082F02AtanDown)) = q11EdgeS001G019082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f4cd526f5d5ffd0e : q11EdgeS001G019082F02AtanShifted.lo = N3.frac (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f5eedfae19e2a20 : q11EdgeS001G019082F02AtanShifted.hi = N3.frac (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanShifted_exact : atanS q11EdgeS001G019082F02AtanReduced = q11EdgeS001G019082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082F02AtanReduced q11EdgeS001G019082F02AtanRatio q11EdgeS001G019082F02AtanIndex q11EdgeS001G019082F02AtanSeries q11EdgeS001G019082F02AtanShifted
    q11EdgeS001G019082F02AtanIndex_exact q11EdgeS001G019082F02AtanRatio_exact q11EdgeS001G019082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F02AtanSeries.lo = N3.frac (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36f553a43cf98ee
  have hBridge5 : q11EdgeS001G019082F02AtanSeries.hi = N3.frac (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_793ccd3fc9b5be66
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082F02AtanSeries.lo) = N3.frac (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082F02AtanSeries.hi) = N3.frac (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082F02AtanShifted.lo = N3.frac (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4cd526f5d5ffd0e
  have hBridge17 : q11EdgeS001G019082F02AtanShifted.hi = N3.frac (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f5eedfae19e2a20
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082F02AtanSeries.lo) = q11EdgeS001G019082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082F02AtanSeries.hi) = q11EdgeS001G019082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_28ca8ca12f01caf1 : q11EdgeS001G019082F02AtanPositive.lo = N3.frac (4569489538883234914457977519706466072920807389311113468816139502466223262932560468406214736042195520426271463530432361773733661133988524826490046417811033658815258635149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77624cf17875622d : q11EdgeS001G019082F02AtanPositive.hi = N3.frac (4569489538885917012164323018116602406311681079203366089373276614071558588301636822853267561170699417594899059904295544449380582856570634136420283821290870351587427610234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F02AtanPositive_exact : atanP q11EdgeS001G019082F02AtanMagnitude = q11EdgeS001G019082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082F02AtanMagnitude q11EdgeS001G019082F02AtanReduced q11EdgeS001G019082F02AtanShifted q11EdgeS001G019082F02AtanPositive
    q11EdgeS001G019082F02AtanReduced_exact q11EdgeS001G019082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F02AtanMagnitude = N3.frac (1534781432934781687469) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (1 : Int) * 32680902012500000000 < (1534781432934781687469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1502100530922281687468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082F02AtanShifted.lo = N3.frac (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4cd526f5d5ffd0e
  have hBridge24 : q11EdgeS001G019082F02AtanShifted.hi = N3.frac (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f5eedfae19e2a20
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (658349037284118721059788746827902415956388594060066477953955532565907168605030182976292949828902058680007017566183170856055545087476569262582220486470063042139 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4569489538883234914457977519706466072920807389311113468816139502466223262932560468406214736042195520426271463530432361773733661133988524826490046417811033658815258635149905557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082F02AtanShifted.hi) = N3.frac (4569489538883234914457977519706466072920807389311113468816139502466223262932560468406214736042195520426271463530432361773733661133988524826490046417811033658815258635149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (658349037255994888369111778719122914045380752282790318156700349726623823346070911829070714557514742339028862119781174697540235339008618370029214305280948752805 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4569489538885917012164323018116602406311681079203366089373276614071558588301636822853267561170699417594899059904295544449380582856570634136420283821290870351587427610234843499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082F02AtanShifted.lo) = N3.frac (4569489538885917012164323018116602406311681079203366089373276614071558588301636822853267561170699417594899059904295544449380582856570634136420283821290870351587427610234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082F02AtanPositive.lo = N3.frac (4569489538883234914457977519706466072920807389311113468816139502466223262932560468406214736042195520426271463530432361773733661133988524826490046417811033658815258635149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28ca8ca12f01caf1
  have hBridge46 : q11EdgeS001G019082F02AtanPositive.hi = N3.frac (4569489538885917012164323018116602406311681079203366089373276614071558588301636822853267561170699417594899059904295544449380582856570634136420283821290870351587427610234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77624cf17875622d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4569489538883234914457977519706466072920807389311113468816139502466223262932560468406214736042195520426271463530432361773733661133988524826490046417811033658815258635149905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4569489538883234914457977519706466072920807389311113468816139502466223262932560468406214736042195520426271463530432361773733661133988524826490046417811033658815258635149905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082F02AtanShifted.hi) = q11EdgeS001G019082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4569489538885917012164323018116602406311681079203366089373276614071558588301636822853267561170699417594899059904295544449380582856570634136420283821290870351587427610234843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4569489538885917012164323018116602406311681079203366089373276614071558588301636822853267561170699417594899059904295544449380582856570634136420283821290870351587427610234843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082F02AtanShifted.lo) = q11EdgeS001G019082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082F02AtanValue_exact : atanI q11EdgeS001G019082F02AtanArgument = q11EdgeS001G019082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082F02AtanArgument q11EdgeS001G019082F02AtanMagnitude q11EdgeS001G019082F02AtanPositive q11EdgeS001G019082F02AtanValue
    q11EdgeS001G019082F02AtanMagnitude_exact q11EdgeS001G019082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F02AtanArgument = N3.frac (1534781432934781687469) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (0 : Int) * 32680902012500000000 ≤ (1534781432934781687469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534781432934781687469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082F02AtanPositive.lo = N3.frac (4569489538883234914457977519706466072920807389311113468816139502466223262932560468406214736042195520426271463530432361773733661133988524826490046417811033658815258635149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28ca8ca12f01caf1
  have hBridge10 : q11EdgeS001G019082F02AtanPositive.hi = N3.frac (4569489538885917012164323018116602406311681079203366089373276614071558588301636822853267561170699417594899059904295544449380582856570634136420283821290870351587427610234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77624cf17875622d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1703699888835 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4569489538883234914457977519706466072920807389311113468816139502466223262932560468406214736042195520426271463530432361773733661133988524826490046417811033658815258635149905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2030715562662529343396351312372989481218022476104949630339744817804960777137776066694552479582234585315413795792315409072121013634129104517819153107510769600112748749737951232 rfl
  have hInt13 : (4569489538883234914457977519706466072920807389311113468816139502466223262932560468406214736042195520426271463530432361773733661133988524826490046417811033658815258635149905557 : Int) * 1099511627776 < ((1703699888835 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 918282035991104867298531285498994595013950343175247438505752375712846160043195239799785546594172469861820017938203458900082812788059046083924517397758068799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G019082F02AtanPositive.lo) = N3.frac (1703699888835) 1099511627776 := root129_rdn_cert (1703699888835 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1703699888837 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4569489538885917012164323018116602406311681079203366089373276614071558588301636822853267561170699417594899059904295544449380582856570634136420283821290870351587427610234843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2030715578967110133880488699180757841228166537004258157095471707154884291667792923101010804843273579118803027278386478139826092388900362418310411466821854905878453218101428223 rfl
  have hInt17 : (4569489538885917012164323018116602406311681079203366089373276614071558588301636822853267561170699417594899059904295544449380582856570634136420283821290870351587427610234843499 : Int) * 1099511627776 ≤ (1703699888837 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 918282019686524076814393898691226235003806282275938911750025486362922645513178383393327221333133476058430786452132389832377734033287788183433259038446983494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G019082F02AtanPositive.hi) = N3.frac (1703699888837) 1099511627776 := root129_rup_cert (1703699888837 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082F02AtanValue.lo = N3.frac (1703699888835) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G019082F02AtanValue.hi = N3.frac (1703699888837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703699888835 : Int) * 1099511627776 = (1703699888835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082F02AtanPositive.lo) = q11EdgeS001G019082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703699888837 : Int) * 1099511627776 = (1703699888837 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082F02AtanPositive.hi) = q11EdgeS001G019082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082F02 : EV := ⟨⟨((1677737638665 : Rat) / 549755813888), ((838868819361 : Rat) / 274877906944)⟩, ⟨((436968484537 : Rat) / 274877906944), ((1747873938171 : Rat) / 1099511627776)⟩, ⟨((1703699888835 : Rat) / 1099511627776), ((1703699888837 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G019082F02AtU_exact : edge q11EdgeS001G019082F02U q11EdgeS001G019082Y = q11EdgeS001G019082F02 := by
  refine q11Edge082_exact q11EdgeS001G019082F02U q11EdgeS001G019082Y q11EdgeS001G019082F02LogArgument q11EdgeS001G019082F02AtanArgument q11EdgeS001G019082F02LogValue q11EdgeS001G019082F02AtanValue q11EdgeS001G019082F02
    q11EdgeS001G019082F02LogArgument_exact q11EdgeS001G019082F02AtanArgument_exact q11EdgeS001G019082F02LogValue_exact q11EdgeS001G019082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F02U = N3.frac (1534781432934781687469) (313151729055571405000) := rfl
  have hBridge5 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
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
  have hInt17 : 0 < (313151729055571405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313151729055571404999 rfl
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (1534781432934781687469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534781432934781687469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082F02LogValue.lo = N3.frac (436968484537) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G019082F02LogValue.hi = N3.frac (1747873938171) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (436968484537 : Int) * (274877906944 : Int) = (436968484537 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.lo) = N3.frac (436968484537) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1747873938171 : Int) * (1099511627776 : Int) = (1747873938171 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.hi) = N3.frac (1747873938171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082F02AtanValue.lo = N3.frac (1703699888835) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G019082F02AtanValue.hi = N3.frac (1703699888837) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((436968484537 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (162090577593 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.lo) - (1 : Rat)) = N3.frac (162090577593) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86078491838690057668337336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1534781432934781687469 : Int) * (162090577593 : Int) * (86078491838690057668337336320000 : Int) = (248773608943410956821209420282117 : Int) * 313151729055571405000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.lo) - (1 : Rat))) = N3.frac (248773608943410956821209420282117) (86078491838690057668337336320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (1703699888835 : Int) * (2151962295967251441708433408 : Int) = (347990307035773611127734375 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082F02AtanValue.lo) = N3.frac (347990307035773611127734375) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86078491838690057668337336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86078491838690057668337336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((248773608943410956821209420282117 : Int) * 2151962295967251441708433408 + (347990307035773611127734375 : Int) * 86078491838690057668337336320000) * (86078491838690057668337336320000 : Int) = (262693221224841901266318795282117 : Int) * 86078491838690057668337336320000 * 2151962295967251441708433408 := rfl
  have hBridge57 : ((q11EdgeS001G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F02AtanValue.lo)) = N3.frac (262693221224841901266318795282117) (86078491838690057668337336320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1747873938171 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648362310395 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.hi) - (1 : Rat)) = N3.frac (648362310395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68862793470952046134669869056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1534781432934781687469 : Int) * (648362310395 : Int) * (68862793470952046134669869056000 : Int) = (199018887161788760048467531988051 : Int) * 313151729055571405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.hi) - (1 : Rat))) = N3.frac (199018887161788760048467531988051) (68862793470952046134669869056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (1703699888837 : Int) * (2151962295967251441708433408 : Int) = (347990307036182122402890625 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082F02AtanValue.hi) = N3.frac (347990307036182122402890625) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68862793470952046134669869056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68862793470952046134669869056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((199018887161788760048467531988051 : Int) * 2151962295967251441708433408 + (347990307036182122402890625 : Int) * 68862793470952046134669869056000) * (68862793470952046134669869056000 : Int) = (210154576986946587965360031988051 : Int) * 68862793470952046134669869056000 * 2151962295967251441708433408 := rfl
  have hBridge77 : ((q11EdgeS001G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F02AtanValue.hi)) = N3.frac (210154576986946587965360031988051) (68862793470952046134669869056000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86078491838690057668337336320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3355475277330 : Int) * 86078491838690057668337336320000 ≤ (262693221224841901266318795282117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70128471002937535638290187681792 rfl
  have hInt80 : (262693221224841901266318795282117 : Int) * 1099511627776 < ((3355475277330 : Int)+1) * 86078491838690057668337336320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15950020835752522030047148638207 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F02AtanValue.lo))) = N3.frac (3355475277330) 1099511627776 := root129_rdn_cert (3355475277330 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68862793470952046134669869056000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3355475277444 : Int)-1) * 68862793470952046134669869056000 < (210154576986946587965360031988051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51526472682266061179303887896575 rfl
  have hInt84 : (210154576986946587965360031988051 : Int) * 1099511627776 ≤ (3355475277444 : Int) * 68862793470952046134669869056000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17336320788685984955365981159424 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F02AtanValue.hi))) = N3.frac (3355475277444) 1099511627776 := root129_rup_cert (3355475277444 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082F02.g.lo = N3.frac (1677737638665) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3355475277330 : Int) * 549755813888 = (1677737638665 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F02AtanValue.lo))) = q11EdgeS001G019082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082F02.g.hi = N3.frac (838868819361) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3355475277444 : Int) * 274877906944 = (838868819361 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F02AtanValue.hi))) = q11EdgeS001G019082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082F02.l.lo = N3.frac (436968484537) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (436968484537 : Int) * 274877906944 = (436968484537 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.lo) = q11EdgeS001G019082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082F02.l.hi = N3.frac (1747873938171) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1747873938171 : Int) * 1099511627776 = (1747873938171 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F02LogValue.hi) = q11EdgeS001G019082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082F02.a.lo = N3.frac (1703699888835) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1703699888835 : Int) * 1099511627776 = (1703699888835 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G019082F02AtanValue.lo = q11EdgeS001G019082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082F02.a.hi = N3.frac (1703699888837) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1703699888837 : Int) * 1099511627776 = (1703699888837 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G019082F02AtanValue.hi = q11EdgeS001G019082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082F02_exact : edge (q11EdgeS001G019082X + frequencyEdge 2) q11EdgeS001G019082Y = q11EdgeS001G019082F02 := by
  rw [q11EdgeS001G019082F02U_exact]
  exact q11EdgeS001G019082F02AtU_exact

end Li2Lean.P0.Q11Data
end
