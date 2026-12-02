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
def q11EdgeS001G019082F01U : Rat := ((1221629703879210282469 : Rat) / 313151729055571405000)
def q11EdgeS001G019082F01LogArgument : Rat := ((1493447174756357628817468124213218768735961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082F01AtanArgument : Rat := ((1221629703879210282469 : Rat) / 32680902012500000000)
theorem q11EdgeS001G019082F01U_exact : q11EdgeS001G019082X + frequencyEdge 1 = q11EdgeS001G019082F01U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 2 + (3 : Int) * 313151729055571405000) * (313151729055571405000 : Int) = (1221629703879210282469 : Int) * 313151729055571405000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G019082X + frequencyEdge 1) = N3.frac (1221629703879210282469) (313151729055571405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082F01U = N3.frac (1221629703879210282469) (313151729055571405000) := rfl
  have hInt9 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1221629703879210282469 : Int) * 313151729055571405000 = (1221629703879210282469 : Int) * 313151729055571405000 := rfl
  have hBridge12 : (q11EdgeS001G019082X + frequencyEdge 1) = q11EdgeS001G019082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082F01LogArgument_exact : q11EdgeS001G019082F01U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082F01LogArgument := by
  have hBridge1 : q11EdgeS001G019082F01U = N3.frac (1221629703879210282469) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1221629703879210282469 : Int) * (1221629703879210282469 : Int) * (98064005410494004120506671053674025000000 : Int) = (1492379133400007002267311874213218768735961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082F01U * q11EdgeS001G019082F01U) = N3.frac (1492379133400007002267311874213218768735961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01U ^ 2) = (q11EdgeS001G019082F01U * q11EdgeS001G019082F01U) := pow_two q11EdgeS001G019082F01U
  have hBridge8 : (q11EdgeS001G019082F01U ^ 2) = N3.frac (1492379133400007002267311874213218768735961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1492379133400007002267311874213218768735961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (1493447174756357628817468124213218768735961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082F01U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (1493447174756357628817468124213218768735961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082F01LogArgument = N3.frac (1493447174756357628817468124213218768735961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1493447174756357628817468124213218768735961 : Int) * 98064005410494004120506671053674025000000 = (1493447174756357628817468124213218768735961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082F01U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082F01AtanArgument_exact : q11EdgeS001G019082F01U / q11EdgeS001G019082Y = q11EdgeS001G019082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G019082F01U = N3.frac (1221629703879210282469) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1221629703879210282469 : Int) * 62630345811114281 * (32680902012500000000 : Int) = (1221629703879210282469 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082F01U / q11EdgeS001G019082Y) = N3.frac (1221629703879210282469) (32680902012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082F01AtanArgument = N3.frac (1221629703879210282469) (32680902012500000000) := rfl
  have hInt10 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1221629703879210282469 : Int) * 32680902012500000000 = (1221629703879210282469 : Int) * 32680902012500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082F01U / q11EdgeS001G019082Y) = q11EdgeS001G019082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082F01LogK : Int := 4
def q11EdgeS001G019082F01LogDown : Rat := ((32704694995 : Rat) / 34359738368)
def q11EdgeS001G019082F01LogUp : Rat := ((1046550239841 : Rat) / 1099511627776)
def q11EdgeS001G019082F01LogY : Rat := ((-1655043373 : Rat) / 67064433363)
theorem q11EdgeS001G019082F01LogK_exact : logRed q11EdgeS001G019082F01LogArgument = q11EdgeS001G019082F01LogK := by
  have hBridge1 : q11EdgeS001G019082F01LogArgument = N3.frac (1493447174756357628817468124213218768735961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-25088641618269705523807287932571634390359 : Int) * 1493447174756357628817468124213218768735961 + (382082710026344553488910308352156674572051 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082F01LogArgument.num = (1493447174756357628817468124213218768735961 : Int) ∧ q11EdgeS001G019082F01LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (-25088641618269705523807287932571634390359) (382082710026344553488910308352156674572051) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1493447174756357628817468124213218768735961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1493447174756357628817468124213218768735961 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1493447174756357628817468124213218768735961 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1493447174756357628817468124213218768735961 : Int) * 1 * (1569024086567904065928106736858784400000000 : Int) = (1493447174756357628817468124213218768735961 : Int) * 98064005410494004120506671053674025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082F01LogArgument / pow2z (4 : Int)) = N3.frac (1493447174756357628817468124213218768735961) (1569024086567904065928106736858784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1569024086567904065928106736858784400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1569024086567904065928106736858784399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1493447174756357628817468124213218768735961 : Int) * 3 ≤ (4 : Int) * 1569024086567904065928106736858784400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1795754822002543377260022574795481293792117 rfl
  have hBridge42 : (q11EdgeS001G019082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1569024086567904065928106736858784400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1569024086567904065928106736858784399999999 rfl
  have hInt45 : (2 : Int) * 1569024086567904065928106736858784400000000 ≤ (1493447174756357628817468124213218768735961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1342293351133264754596190898922087506207883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G019082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G019082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1493447174756357628817468124213218768735961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G019082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G019082F01LogDown_exact : rdn (q11EdgeS001G019082F01LogArgument / pow2z q11EdgeS001G019082F01LogK) = q11EdgeS001G019082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G019082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F01LogArgument = N3.frac (1493447174756357628817468124213218768735961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569024086567904065928106736858784400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1493447174756357628817468124213218768735961 : Int) * 1 * (1569024086567904065928106736858784400000000 : Int) = (1493447174756357628817468124213218768735961 : Int) * 98064005410494004120506671053674025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F01LogArgument / pow2z q11EdgeS001G019082F01LogK) = N3.frac (1493447174756357628817468124213218768735961) (1569024086567904065928106736858784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1569024086567904065928106736858784400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046550239840 : Int) * 1569024086567904065928106736858784400000000 ≤ (1493447174756357628817468124213218768735961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1454190022718705579988945678420481057652736 rfl
  have hInt18 : (1493447174756357628817468124213218768735961 : Int) * 1099511627776 < ((1046550239840 : Int)+1) * 1569024086567904065928106736858784400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114834063849198485939161058438303342347263 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082F01LogArgument / pow2z q11EdgeS001G019082F01LogK)) = N3.frac (1046550239840) 1099511627776 := root129_rdn_cert (1046550239840 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082F01LogDown = N3.frac (32704694995) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046550239840 : Int) * 34359738368 = (32704694995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082F01LogArgument / pow2z q11EdgeS001G019082F01LogK)) = q11EdgeS001G019082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082F01LogUp_exact : rup (q11EdgeS001G019082F01LogArgument / pow2z q11EdgeS001G019082F01LogK) = q11EdgeS001G019082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G019082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F01LogArgument = N3.frac (1493447174756357628817468124213218768735961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1569024086567904065928106736858784400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1493447174756357628817468124213218768735961 : Int) * 1 * (1569024086567904065928106736858784400000000 : Int) = (1493447174756357628817468124213218768735961 : Int) * 98064005410494004120506671053674025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F01LogArgument / pow2z q11EdgeS001G019082F01LogK) = N3.frac (1493447174756357628817468124213218768735961) (1569024086567904065928106736858784400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1569024086567904065928106736858784400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046550239841 : Int)-1) * 1569024086567904065928106736858784400000000 < (1493447174756357628817468124213218768735961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1454190022718705579988945678420481057652735 rfl
  have hInt18 : (1493447174756357628817468124213218768735961 : Int) * 1099511627776 ≤ (1046550239841 : Int) * 1569024086567904065928106736858784400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114834063849198485939161058438303342347264 rfl
  have hBridge19 : (rup (q11EdgeS001G019082F01LogArgument / pow2z q11EdgeS001G019082F01LogK)) = N3.frac (1046550239841) 1099511627776 := root129_rup_cert (1046550239841 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082F01LogUp = N3.frac (1046550239841) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046550239841 : Int) * 1099511627776 = (1046550239841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082F01LogArgument / pow2z q11EdgeS001G019082F01LogK)) = q11EdgeS001G019082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082F01LogY_exact : logCoordinate q11EdgeS001G019082F01LogDown = q11EdgeS001G019082F01LogY := by
  have hBridge1 : q11EdgeS001G019082F01LogDown = N3.frac (32704694995) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((32704694995 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-1655043373 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082F01LogDown - (1 : Rat)) = N3.frac (-1655043373) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((32704694995 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (67064433363 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082F01LogDown + (1 : Rat)) = N3.frac (67064433363) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1655043373 : Int) * 34359738368 * (67064433363 : Int) = (-1655043373 : Int) * 34359738368 * (67064433363 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082F01LogDown - (1 : Rat)) / (q11EdgeS001G019082F01LogDown + (1 : Rat))) = N3.frac (-1655043373) (67064433363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082F01LogDown = ((q11EdgeS001G019082F01LogDown - (1 : Rat)) / (q11EdgeS001G019082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082F01LogDown = N3.frac (-1655043373) (67064433363) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt23 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1655043373 : Int) * 67064433363 = (-1655043373 : Int) * 67064433363 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082F01LogDown = q11EdgeS001G019082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082F01LogH0 : Rat := ((708714818052908961951987870046122006946769218317062416509473702270301720573524431099044891106691755620806846828 : Rat) / 708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865)
def q11EdgeS001G019082F01LogH1 : Rat := ((52533494212516229611118359299704031783490644308622443451245674531053706083110308256903147 : Rat) / 157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585)
def q11EdgeS001G019082F01LogH2 : Rat := ((7008631983496893254297523361522449033700760809221159362931595227488 : Rat) / 35027914958376708934086505803386989580436969281898565546246397289465)
def q11EdgeS001G019082F01LogH3 : Rat := ((222621700528263680960802697337345979971769511 : Rat) / 1557613717559615897851535809547309592014848797)
def q11EdgeS001G019082F01LogH4 : Rat := ((5499852551377949260180 : Rat) / 49474020445302942387459)
def q11EdgeS001G019082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082F01LogP1 : Rat := ((2739168566511217129 : Rat) / 4497638222300267489769)
def q11EdgeS001G019082F01LogP2 : Rat := ((7503044435763116136576476980983002641 : Rat) / 20228749578696310361708257266848176519673361)
def q11EdgeS001G019082F01LogP3 : Rat := ((20552103471579218778727893756765419065674901013931437689 : Rat) / 90981597294484958270354560528277895014121998134801468951289343609)
def q11EdgeS001G019082F01LogP4 : Rat := ((56295675805035857789180017366043645859064420293758707540597702552212974881 : Rat) / 409202309517606153955610721211563252392645502658437528322524545158307267339474133036321)
def q11EdgeS001G019082F01LogP5 : Rat := ((154203345595660279919133353445437766263224300962439989252617058770494762974121080261213936649 : Rat) / 1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849)
def q11EdgeS001G019082F01LogP6 : Rat := ((422388957106498576386859346879506630573998240020897750643196988760027611527409737166645964219572534082489660721 : Rat) / 8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881)
theorem q11EdgeS001G019082F01LogH6_exact : hsum (q11EdgeS001G019082F01LogY ^ 2) 6 0 = q11EdgeS001G019082F01LogH6 := by
  have hBridge1 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt2 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge6 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge8 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082F01LogH5_exact : hsum (q11EdgeS001G019082F01LogY ^ 2) 5 1 = q11EdgeS001G019082F01LogH5 := by
  have hBridge1 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt2 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge6 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge8 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2739168566511217129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4497638222300267489769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH6)) = q11EdgeS001G019082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 5 0 q11EdgeS001G019082F01LogH6 q11EdgeS001G019082F01LogH5 q11EdgeS001G019082F01LogH6_exact hBridge32
theorem q11EdgeS001G019082F01LogH4_exact : hsum (q11EdgeS001G019082F01LogY ^ 2) 4 2 = q11EdgeS001G019082F01LogH4 := by
  have hBridge1 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt2 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge6 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge8 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F01LogH4 = N3.frac (5499852551377949260180) (49474020445302942387459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49474020445302942387459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2739168566511217129 : Int) * (1 : Int) * (49474020445302942387459 : Int) = (2739168566511217129 : Int) * 4497638222300267489769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH5) = N3.frac (2739168566511217129) (49474020445302942387459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49474020445302942387459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49474020445302942387459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49474020445302942387459 + (2739168566511217129 : Int) * 9) * (49474020445302942387459 : Int) = (5499852551377949260180 : Int) * 9 * 49474020445302942387459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH5)) = N3.frac (5499852551377949260180) (49474020445302942387459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49474020445302942387459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49474020445302942387459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5499852551377949260180 : Int) * 49474020445302942387459 = (5499852551377949260180 : Int) * 49474020445302942387459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH5)) = q11EdgeS001G019082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 4 1 q11EdgeS001G019082F01LogH5 q11EdgeS001G019082F01LogH4 q11EdgeS001G019082F01LogH5_exact hBridge32
theorem q11EdgeS001G019082F01LogH3_exact : hsum (q11EdgeS001G019082F01LogY ^ 2) 3 3 = q11EdgeS001G019082F01LogH3 := by
  have hBridge1 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt2 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge6 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge8 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F01LogH3 = N3.frac (222621700528263680960802697337345979971769511) (1557613717559615897851535809547309592014848797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F01LogH4 = N3.frac (5499852551377949260180) (49474020445302942387459) := rfl
  have hInt19 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49474020445302942387459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (222516245365659413978790829935329941716406971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2739168566511217129 : Int) * (5499852551377949260180 : Int) * (222516245365659413978790829935329941716406971 : Int) = (15065023229180997430266771716576893623220 : Int) * 4497638222300267489769 * 49474020445302942387459 := rfl
  have hBridge23 : ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH4) = N3.frac (15065023229180997430266771716576893623220) (222516245365659413978790829935329941716406971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222516245365659413978790829935329941716406971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1557613717559615897851535809547309592014848797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 222516245365659413978790829935329941716406971 + (15065023229180997430266771716576893623220 : Int) * 7) * (1557613717559615897851535809547309592014848797 : Int) = (222621700528263680960802697337345979971769511 : Int) * 7 * 222516245365659413978790829935329941716406971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH4)) = N3.frac (222621700528263680960802697337345979971769511) (1557613717559615897851535809547309592014848797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1557613717559615897851535809547309592014848797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1557613717559615897851535809547309592014848797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (222621700528263680960802697337345979971769511 : Int) * 1557613717559615897851535809547309592014848797 = (222621700528263680960802697337345979971769511 : Int) * 1557613717559615897851535809547309592014848797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH4)) = q11EdgeS001G019082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 3 2 q11EdgeS001G019082F01LogH4 q11EdgeS001G019082F01LogH3 q11EdgeS001G019082F01LogH4_exact hBridge32
theorem q11EdgeS001G019082F01LogH2_exact : hsum (q11EdgeS001G019082F01LogY ^ 2) 2 4 = q11EdgeS001G019082F01LogH2 := by
  have hBridge1 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt2 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge6 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge8 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F01LogH2 = N3.frac (7008631983496893254297523361522449033700760809221159362931595227488) (35027914958376708934086505803386989580436969281898565546246397289465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F01LogH3 = N3.frac (222621700528263680960802697337345979971769511) (1557613717559615897851535809547309592014848797) := rfl
  have hInt19 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1557613717559615897851535809547309592014848797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7005582991675341786817301160677397916087393856379713109249279457893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2739168566511217129 : Int) * (222621700528263680960802697337345979971769511 : Int) * (7005582991675341786817301160677397916087393856379713109249279457893 : Int) = (609798364310293496044440169010223522673390568289250736463153919 : Int) * 4497638222300267489769 * 1557613717559615897851535809547309592014848797 := rfl
  have hBridge23 : ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH3) = N3.frac (609798364310293496044440169010223522673390568289250736463153919) (7005582991675341786817301160677397916087393856379713109249279457893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7005582991675341786817301160677397916087393856379713109249279457893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35027914958376708934086505803386989580436969281898565546246397289465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7005582991675341786817301160677397916087393856379713109249279457893 + (609798364310293496044440169010223522673390568289250736463153919 : Int) * 5) * (35027914958376708934086505803386989580436969281898565546246397289465 : Int) = (7008631983496893254297523361522449033700760809221159362931595227488 : Int) * 5 * 7005582991675341786817301160677397916087393856379713109249279457893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH3)) = N3.frac (7008631983496893254297523361522449033700760809221159362931595227488) (35027914958376708934086505803386989580436969281898565546246397289465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35027914958376708934086505803386989580436969281898565546246397289465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35027914958376708934086505803386989580436969281898565546246397289465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7008631983496893254297523361522449033700760809221159362931595227488 : Int) * 35027914958376708934086505803386989580436969281898565546246397289465 = (7008631983496893254297523361522449033700760809221159362931595227488 : Int) * 35027914958376708934086505803386989580436969281898565546246397289465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH3)) = q11EdgeS001G019082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 2 3 q11EdgeS001G019082F01LogH3 q11EdgeS001G019082F01LogH2 q11EdgeS001G019082F01LogH3_exact hBridge32
theorem q11EdgeS001G019082F01LogH1_exact : hsum (q11EdgeS001G019082F01LogY ^ 2) 1 5 = q11EdgeS001G019082F01LogH1 := by
  have hBridge1 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt2 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge6 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge8 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F01LogH1 = N3.frac (52533494212516229611118359299704031783490644308622443451245674531053706083110308256903147) (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F01LogH2 = N3.frac (7008631983496893254297523361522449033700760809221159362931595227488) (35027914958376708934086505803386989580436969281898565546246397289465) := rfl
  have hInt19 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35027914958376708934086505803386989580436969281898565546246397289465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2739168566511217129 : Int) * (7008631983496893254297523361522449033700760809221159362931595227488 : Int) * (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 : Int) = (19197824423439853481650077553414393101138134122960649855024569070940107877794517241952 : Int) * 4497638222300267489769 * 35027914958376708934086505803386989580436969281898565546246397289465 := rfl
  have hBridge23 : ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH2) = N3.frac (19197824423439853481650077553414393101138134122960649855024569070940107877794517241952) (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 + (19197824423439853481650077553414393101138134122960649855024569070940107877794517241952 : Int) * 3) * (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 : Int) = (52533494212516229611118359299704031783490644308622443451245674531053706083110308256903147 : Int) * 3 * 157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH2)) = N3.frac (52533494212516229611118359299704031783490644308622443451245674531053706083110308256903147) (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52533494212516229611118359299704031783490644308622443451245674531053706083110308256903147 : Int) * 157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 = (52533494212516229611118359299704031783490644308622443451245674531053706083110308256903147 : Int) * 157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH2)) = q11EdgeS001G019082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 1 4 q11EdgeS001G019082F01LogH2 q11EdgeS001G019082F01LogH1 q11EdgeS001G019082F01LogH2_exact hBridge32
theorem q11EdgeS001G019082F01LogH0_exact : hsum (q11EdgeS001G019082F01LogY ^ 2) 0 6 = q11EdgeS001G019082F01LogH0 := by
  have hBridge1 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt2 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge6 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge8 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F01LogH0 = N3.frac (708714818052908961951987870046122006946769218317062416509473702270301720573524431099044891106691755620806846828) (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F01LogH1 = N3.frac (52533494212516229611118359299704031783490644308622443451245674531053706083110308256903147) (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585) := rfl
  have hInt19 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2739168566511217129 : Int) * (52533494212516229611118359299704031783490644308622443451245674531053706083110308256903147 : Int) * (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 : Int) = (143898096035923402003274476666943771085187636323346236645578860705039767768092436856496839946276223240404963 : Int) * 4497638222300267489769 * 157542889164278369272910127666451852171168518523498448404171949885948297925697541218983585 := rfl
  have hBridge23 : ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH1) = N3.frac (143898096035923402003274476666943771085187636323346236645578860705039767768092436856496839946276223240404963) (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 + (143898096035923402003274476666943771085187636323346236645578860705039767768092436856496839946276223240404963 : Int) * 1) * (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 : Int) = (708714818052908961951987870046122006946769218317062416509473702270301720573524431099044891106691755620806846828 : Int) * 1 * 708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH1)) = N3.frac (708714818052908961951987870046122006946769218317062416509473702270301720573524431099044891106691755620806846828) (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (708714818052908961951987870046122006946769218317062416509473702270301720573524431099044891106691755620806846828 : Int) * 708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 = (708714818052908961951987870046122006946769218317062416509473702270301720573524431099044891106691755620806846828 : Int) * 708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082F01LogY ^ 2) * q11EdgeS001G019082F01LogH1)) = q11EdgeS001G019082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 0 5 q11EdgeS001G019082F01LogH1 q11EdgeS001G019082F01LogH0 q11EdgeS001G019082F01LogH1_exact hBridge32
theorem q11EdgeS001G019082F01LogP0_exact : (q11EdgeS001G019082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082F01LogP0 := by
  have hBridge1 : q11EdgeS001G019082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082F01LogP1_exact : (q11EdgeS001G019082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082F01LogP1 := by
  have hBridge1 : q11EdgeS001G019082F01LogP1 = N3.frac (2739168566511217129) (4497638222300267489769) := rfl
  have hBridge2 : q11EdgeS001G019082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt4 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge8 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge10 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2739168566511217129 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 1 * 4497638222300267489769 := rfl
  have hBridge15 : (q11EdgeS001G019082F01LogP0 * (q11EdgeS001G019082F01LogY ^ 2)) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2739168566511217129 : Int) * 4497638222300267489769 = (2739168566511217129 : Int) * 4497638222300267489769 := rfl
  have hBridge19 : (q11EdgeS001G019082F01LogP0 * (q11EdgeS001G019082F01LogY ^ 2)) = q11EdgeS001G019082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 0 q11EdgeS001G019082F01LogP0 q11EdgeS001G019082F01LogP1 q11EdgeS001G019082F01LogP0_exact hBridge19
theorem q11EdgeS001G019082F01LogP2_exact : (q11EdgeS001G019082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082F01LogP2 := by
  have hBridge1 : q11EdgeS001G019082F01LogP2 = N3.frac (7503044435763116136576476980983002641) (20228749578696310361708257266848176519673361) := rfl
  have hBridge2 : q11EdgeS001G019082F01LogP1 = N3.frac (2739168566511217129) (4497638222300267489769) := rfl
  have hBridge3 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt4 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge8 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge10 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge9.trans hBridge8
  have hInt11 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20228749578696310361708257266848176519673361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2739168566511217129 : Int) * (2739168566511217129 : Int) * (20228749578696310361708257266848176519673361 : Int) = (7503044435763116136576476980983002641 : Int) * 4497638222300267489769 * 4497638222300267489769 := rfl
  have hBridge15 : (q11EdgeS001G019082F01LogP1 * (q11EdgeS001G019082F01LogY ^ 2)) = N3.frac (7503044435763116136576476980983002641) (20228749578696310361708257266848176519673361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20228749578696310361708257266848176519673361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20228749578696310361708257266848176519673361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7503044435763116136576476980983002641 : Int) * 20228749578696310361708257266848176519673361 = (7503044435763116136576476980983002641 : Int) * 20228749578696310361708257266848176519673361 := rfl
  have hBridge19 : (q11EdgeS001G019082F01LogP1 * (q11EdgeS001G019082F01LogY ^ 2)) = q11EdgeS001G019082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 1 q11EdgeS001G019082F01LogP1 q11EdgeS001G019082F01LogP2 q11EdgeS001G019082F01LogP1_exact hBridge19
theorem q11EdgeS001G019082F01LogP3_exact : (q11EdgeS001G019082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082F01LogP3 := by
  have hBridge1 : q11EdgeS001G019082F01LogP3 = N3.frac (20552103471579218778727893756765419065674901013931437689) (90981597294484958270354560528277895014121998134801468951289343609) := rfl
  have hBridge2 : q11EdgeS001G019082F01LogP2 = N3.frac (7503044435763116136576476980983002641) (20228749578696310361708257266848176519673361) := rfl
  have hBridge3 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt4 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge8 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge10 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge9.trans hBridge8
  have hInt11 : (20228749578696310361708257266848176519673361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90981597294484958270354560528277895014121998134801468951289343609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7503044435763116136576476980983002641 : Int) * (2739168566511217129 : Int) * (90981597294484958270354560528277895014121998134801468951289343609 : Int) = (20552103471579218778727893756765419065674901013931437689 : Int) * 20228749578696310361708257266848176519673361 * 4497638222300267489769 := rfl
  have hBridge15 : (q11EdgeS001G019082F01LogP2 * (q11EdgeS001G019082F01LogY ^ 2)) = N3.frac (20552103471579218778727893756765419065674901013931437689) (90981597294484958270354560528277895014121998134801468951289343609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90981597294484958270354560528277895014121998134801468951289343609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (90981597294484958270354560528277895014121998134801468951289343609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20552103471579218778727893756765419065674901013931437689 : Int) * 90981597294484958270354560528277895014121998134801468951289343609 = (20552103471579218778727893756765419065674901013931437689 : Int) * 90981597294484958270354560528277895014121998134801468951289343609 := rfl
  have hBridge19 : (q11EdgeS001G019082F01LogP2 * (q11EdgeS001G019082F01LogY ^ 2)) = q11EdgeS001G019082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 2 q11EdgeS001G019082F01LogP2 q11EdgeS001G019082F01LogP3 q11EdgeS001G019082F01LogP2_exact hBridge19
theorem q11EdgeS001G019082F01LogP4_exact : (q11EdgeS001G019082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082F01LogP4 := by
  have hBridge1 : q11EdgeS001G019082F01LogP4 = N3.frac (56295675805035857789180017366043645859064420293758707540597702552212974881) (409202309517606153955610721211563252392645502658437528322524545158307267339474133036321) := rfl
  have hBridge2 : q11EdgeS001G019082F01LogP3 = N3.frac (20552103471579218778727893756765419065674901013931437689) (90981597294484958270354560528277895014121998134801468951289343609) := rfl
  have hBridge3 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt4 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge8 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge10 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge9.trans hBridge8
  have hInt11 : (90981597294484958270354560528277895014121998134801468951289343609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (409202309517606153955610721211563252392645502658437528322524545158307267339474133036321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20552103471579218778727893756765419065674901013931437689 : Int) * (2739168566511217129 : Int) * (409202309517606153955610721211563252392645502658437528322524545158307267339474133036321 : Int) = (56295675805035857789180017366043645859064420293758707540597702552212974881 : Int) * 90981597294484958270354560528277895014121998134801468951289343609 * 4497638222300267489769 := rfl
  have hBridge15 : (q11EdgeS001G019082F01LogP3 * (q11EdgeS001G019082F01LogY ^ 2)) = N3.frac (56295675805035857789180017366043645859064420293758707540597702552212974881) (409202309517606153955610721211563252392645502658437528322524545158307267339474133036321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (409202309517606153955610721211563252392645502658437528322524545158307267339474133036321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (409202309517606153955610721211563252392645502658437528322524545158307267339474133036321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56295675805035857789180017366043645859064420293758707540597702552212974881 : Int) * 409202309517606153955610721211563252392645502658437528322524545158307267339474133036321 = (56295675805035857789180017366043645859064420293758707540597702552212974881 : Int) * 409202309517606153955610721211563252392645502658437528322524545158307267339474133036321 := rfl
  have hBridge19 : (q11EdgeS001G019082F01LogP3 * (q11EdgeS001G019082F01LogY ^ 2)) = q11EdgeS001G019082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 3 q11EdgeS001G019082F01LogP3 q11EdgeS001G019082F01LogP4 q11EdgeS001G019082F01LogP3_exact hBridge19
theorem q11EdgeS001G019082F01LogP5_exact : (q11EdgeS001G019082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082F01LogP5 := by
  have hBridge1 : q11EdgeS001G019082F01LogP5 = N3.frac (154203345595660279919133353445437766263224300962439989252617058770494762974121080261213936649) (1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849) := rfl
  have hBridge2 : q11EdgeS001G019082F01LogP4 = N3.frac (56295675805035857789180017366043645859064420293758707540597702552212974881) (409202309517606153955610721211563252392645502658437528322524545158307267339474133036321) := rfl
  have hBridge3 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt4 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge8 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge10 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge9.trans hBridge8
  have hInt11 : (409202309517606153955610721211563252392645502658437528322524545158307267339474133036321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56295675805035857789180017366043645859064420293758707540597702552212974881 : Int) * (2739168566511217129 : Int) * (1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849 : Int) = (154203345595660279919133353445437766263224300962439989252617058770494762974121080261213936649 : Int) * 409202309517606153955610721211563252392645502658437528322524545158307267339474133036321 * 4497638222300267489769 := rfl
  have hBridge15 : (q11EdgeS001G019082F01LogP4 * (q11EdgeS001G019082F01LogY ^ 2)) = N3.frac (154203345595660279919133353445437766263224300962439989252617058770494762974121080261213936649) (1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154203345595660279919133353445437766263224300962439989252617058770494762974121080261213936649 : Int) * 1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849 = (154203345595660279919133353445437766263224300962439989252617058770494762974121080261213936649 : Int) * 1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849 := rfl
  have hBridge19 : (q11EdgeS001G019082F01LogP4 * (q11EdgeS001G019082F01LogY ^ 2)) = q11EdgeS001G019082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 4 q11EdgeS001G019082F01LogP4 q11EdgeS001G019082F01LogP5 q11EdgeS001G019082F01LogP4_exact hBridge19
theorem q11EdgeS001G019082F01LogP6_exact : (q11EdgeS001G019082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082F01LogP6 := by
  have hBridge1 : q11EdgeS001G019082F01LogP6 = N3.frac (422388957106498576386859346879506630573998240020897750643196988760027611527409737166645964219572534082489660721) (8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881) := rfl
  have hBridge2 : q11EdgeS001G019082F01LogP5 = N3.frac (154203345595660279919133353445437766263224300962439989252617058770494762974121080261213936649) (1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849) := rfl
  have hBridge3 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hInt4 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge8 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge10 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge9.trans hBridge8
  have hInt11 : (1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154203345595660279919133353445437766263224300962439989252617058770494762974121080261213936649 : Int) * (2739168566511217129 : Int) * (8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881 : Int) = (422388957106498576386859346879506630573998240020897750643196988760027611527409737166645964219572534082489660721 : Int) * 1840443947939929970259700248232350813443335144625296286422930190674277093001964516005684140952585660772899849 * 4497638222300267489769 := rfl
  have hBridge15 : (q11EdgeS001G019082F01LogP5 * (q11EdgeS001G019082F01LogY ^ 2)) = N3.frac (422388957106498576386859346879506630573998240020897750643196988760027611527409737166645964219572534082489660721) (8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (422388957106498576386859346879506630573998240020897750643196988760027611527409737166645964219572534082489660721 : Int) * 8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881 = (422388957106498576386859346879506630573998240020897750643196988760027611527409737166645964219572534082489660721 : Int) * 8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881 := rfl
  have hBridge19 : (q11EdgeS001G019082F01LogP5 * (q11EdgeS001G019082F01LogY ^ 2)) = q11EdgeS001G019082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01LogY ^ 2) 5 q11EdgeS001G019082F01LogP5 q11EdgeS001G019082F01LogP6 q11EdgeS001G019082F01LogP5_exact hBridge19
def q11EdgeS001G019082F01LogPositive : QI := ⟨((1497107063793 : Rat) / 549755813888), ((748553531897 : Rat) / 274877906944)⟩
theorem q11EdgeS001G019082F01LogPositive_exact : logPos q11EdgeS001G019082F01LogArgument q11EdgeS001G019082F01LogK = q11EdgeS001G019082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082F01LogArgument q11EdgeS001G019082F01LogK q11EdgeS001G019082F01LogDown q11EdgeS001G019082F01LogUp q11EdgeS001G019082F01LogY q11EdgeS001G019082F01LogH0 q11EdgeS001G019082F01LogP6 q11EdgeS001G019082F01LogPositive
    q11EdgeS001G019082F01LogDown_exact q11EdgeS001G019082F01LogUp_exact q11EdgeS001G019082F01LogY_exact q11EdgeS001G019082F01LogH0_exact q11EdgeS001G019082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F01LogDown = N3.frac (32704694995) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G019082F01LogUp = N3.frac (1046550239841) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082F01LogY = N3.frac (-1655043373) (67064433363) := rfl
  have hBridge7 : q11EdgeS001G019082F01LogH0 = N3.frac (708714818052908961951987870046122006946769218317062416509473702270301720573524431099044891106691755620806846828) (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865) := rfl
  have hBridge8 : q11EdgeS001G019082F01LogP6 = N3.frac (422388957106498576386859346879506630573998240020897750643196988760027611527409737166645964219572534082489660721) (8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (32704694995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32704694994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (67064433363 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67064433362 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1655043373 : Int) * 1 < (0 : Int) * 67064433363 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1655043372 rfl
  have hBridge16 : q11EdgeS001G019082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G019082F01LogY) = N3.frac (1655043373) (67064433363) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1655043373) (67064433363))
  have hInt18 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1655043373 : Int) * (708714818052908961951987870046122006946769218317062416509473702270301720573524431099044891106691755620806846828 : Int) * (47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995 : Int) = (-1172953762965367740850946668496219431946710358536044365271370242660237917345709368944069353655636826093951872755707470844 : Int) * 67064433363 * 708570919956873038549984595569455063175684030680739070272828123409596680805756338662188394266745479397566441865 := rfl
  have hBridge22 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogH0) = N3.frac (-1172953762965367740850946668496219431946710358536044365271370242660237917345709368944069353655636826093951872755707470844) (47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1172953762965367740850946668496219431946710358536044365271370242660237917345709368944069353655636826093951872755707470844 : Int) * (47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995 : Int) = (-2345907525930735481701893336992438863893420717072088730542740485320475834691418737888138707311273652187903745511414941688 : Int) * 1 * 47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogH0)) = N3.frac (-2345907525930735481701893336992438863893420717072088730542740485320475834691418737888138707311273652187903745511414941688) (47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (555135976993791521320816465437674518600606328794560860663515889273794079776221035523145839716369815771151635111891952509847464907510217064803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1655043373 : Int) * (422388957106498576386859346879506630573998240020897750643196988760027611527409737166645964219572534082489660721 : Int) * (555135976993791521320816465437674518600606328794560860663515889273794079776221035523145839716369815771151635111891952509847464907510217064803 : Int) = (699072044287491724083005846336035678441054973260250203712629663780839185755457893353329199718798639426041148317309451933 : Int) * 67064433363 * 8277651046255832678551821993684239974014649735833045909090444770836467490339974044509334203414222557160646491450651288042069144881 := rfl
  have hBridge32 : ((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) = N3.frac (699072044287491724083005846336035678441054973260250203712629663780839185755457893353329199718798639426041148317309451933) (555135976993791521320816465437674518600606328794560860663515889273794079776221035523145839716369815771151635111891952509847464907510217064803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (67064433363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1655043373 : Int) * (-1655043373 : Int) * (4497638222300267489769 : Int) = (2739168566511217129 : Int) * 67064433363 * 67064433363 := rfl
  have hBridge37 : (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) = N3.frac (2739168566511217129) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G019082F01LogY ^ 2) = (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogY) := pow_two q11EdgeS001G019082F01LogY
  have hBridge39 : (q11EdgeS001G019082F01LogY ^ 2) = N3.frac (2739168566511217129) (4497638222300267489769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4497638222300267489769 - (2739168566511217129 : Int) * 1) * (4497638222300267489769 : Int) = (4494899053733756272640 : Int) * 1 * 4497638222300267489769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2)) = N3.frac (4494899053733756272640) (4497638222300267489769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (555135976993791521320816465437674518600606328794560860663515889273794079776221035523145839716369815771151635111891952509847464907510217064803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4497638222300267489769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (554797885990655393535592946137176988756386985805105699209338158281068197979925148620777152809724140838826575396542359691137234713032974663680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4494899053733756272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (699072044287491724083005846336035678441054973260250203712629663780839185755457893353329199718798639426041148317309451933 : Int) * 4497638222300267489769 * (554797885990655393535592946137176988756386985805105699209338158281068197979925148620777152809724140838826575396542359691137234713032974663680 : Int) = (699072044287491724083005846336035678441054973260250203712629663780839185755457893353329199718798639426041148317309451933 : Int) * 555135976993791521320816465437674518600606328794560860663515889273794079776221035523145839716369815771151635111891952509847464907510217064803 * (4494899053733756272640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) / ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2))) = N3.frac (699072044287491724083005846336035678441054973260250203712629663780839185755457893353329199718798639426041148317309451933) (554797885990655393535592946137176988756386985805105699209338158281068197979925148620777152809724140838826575396542359691137234713032974663680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (554797885990655393535592946137176988756386985805105699209338158281068197979925148620777152809724140838826575396542359691137234713032974663680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (277398942995327696767796473068588494378193492902552849604669079140534098989962574310388576404862070419413287698271179845568617356516487331840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (699072044287491724083005846336035678441054973260250203712629663780839185755457893353329199718798639426041148317309451933 : Int) * (277398942995327696767796473068588494378193492902552849604669079140534098989962574310388576404862070419413287698271179845568617356516487331840 : Int) = (699072044287491724083005846336035678441054973260250203712629663780839185755457893353329199718798639426041148317309451933 : Int) * 1 * 554797885990655393535592946137176988756386985805105699209338158281068197979925148620777152809724140838826575396542359691137234713032974663680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) / ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2)))) = N3.frac (699072044287491724083005846336035678441054973260250203712629663780839185755457893353329199718798639426041148317309451933) (277398942995327696767796473068588494378193492902552849604669079140534098989962574310388576404862070419413287698271179845568617356516487331840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G019082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G019082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G019082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G019082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1046550239841 : Int) * 34359738368 - (32704694995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS001G019082F01LogUp - q11EdgeS001G019082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046550239840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (32704694995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (1046550239840 : Int) = (1 : Int) * 1099511627776 * (32704694995 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G019082F01LogUp - q11EdgeS001G019082F01LogDown) / q11EdgeS001G019082F01LogDown) = N3.frac (1) (1046550239840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (277398942995327696767796473068588494378193492902552849604669079140534098989962574310388576404862070419413287698271179845568617356516487331840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3051388372948604664445761203754473438160128421928081345651359870545875088889588317414274340453482774613546164680982978301254790921681360650240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2345907525930735481701893336992438863893420717072088730542740485320475834691418737888138707311273652187903745511414941688 : Int) * 277398942995327696767796473068588494378193492902552849604669079140534098989962574310388576404862070419413287698271179845568617356516487331840 - (699072044287491724083005846336035678441054973260250203712629663780839185755457893353329199718798639426041148317309451933 : Int) * 47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995) * (3051388372948604664445761203754473438160128421928081345651359870545875088889588317414274340453482774613546164680982978301254790921681360650240 : Int) = (-150637393120756574614552646810329544622875293491573895766090293628636435292030635108649489802343492806705021125976042966329200912195972968639 : Int) * 47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995 * 277398942995327696767796473068588494378193492902552849604669079140534098989962574310388576404862070419413287698271179845568617356516487331840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) / ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2))))) = N3.frac (-150637393120756574614552646810329544622875293491573895766090293628636435292030635108649489802343492806705021125976042966329200912195972968639) (3051388372948604664445761203754473438160128421928081345651359870545875088889588317414274340453482774613546164680982978301254790921681360650240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G019082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3051388372948604664445761203754473438160128421928081345651359870545875088889588317414274340453482774613546164680982978301254790921681360650240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (291003072066173998303009148002097457710278360550697454991470324568355091942747909299304422421787526570658318012331292944074133960884224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-150637393120756574614552646810329544622875293491573895766090293628636435292030635108649489802343492806705021125976042966329200912195972968639 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3051388372948604664445761203754473438160128421928081345651359870545875088889588317414274340453482774613546164680982978301254790921681360650240) * (291003072066173998303009148002097457710278360550697454991470324568355091942747909299304422421787526570658318012331292944074133960884224000000000000000000000 : Int) = (792465934456838634904453319970980646492107998715548400122184074721823005597185862022704959001689868216715954167635620146881217743457929112667688150932390257 : Int) * 3051388372948604664445761203754473438160128421928081345651359870545875088889588317414274340453482774613546164680982978301254790921681360650240 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) / ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2))))) + ((q11EdgeS001G019082F01LogK : Rat) * L2.lo)) = N3.frac (792465934456838634904453319970980646492107998715548400122184074721823005597185862022704959001689868216715954167635620146881217743457929112667688150932390257) (291003072066173998303009148002097457710278360550697454991470324568355091942747909299304422421787526570658318012331292944074133960884224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (277398942995327696767796473068588494378193492902552849604669079140534098989962574310388576404862070419413287698271179845568617356516487331840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2345907525930735481701893336992438863893420717072088730542740485320475834691418737888138707311273652187903745511414941688 : Int) * 277398942995327696767796473068588494378193492902552849604669079140534098989962574310388576404862070419413287698271179845568617356516487331840 + (699072044287491724083005846336035678441054973260250203712629663780839185755457893353329199718798639426041148317309451933 : Int) * 47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995) * (1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080 : Int) = (-50212464373585524866391020612001575564349721624060370280129028072303643603450927501823675905241139717643926244054157632985431883071721675371 : Int) * 47519907244407318727686772054244224122568616837531672905902655911955236954603627121025194135054123449939584024820305941995 * 277398942995327696767796473068588494378193492902552849604669079140534098989962574310388576404862070419413287698271179845568617356516487331840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) / ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2))))) = N3.frac (-50212464373585524866391020612001575564349721624060370280129028072303643603450927501823675905241139717643926244054157632985431883071721675371) (1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046550239840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-50212464373585524866391020612001575564349721624060370280129028072303643603450927501823675905241139717643926244054157632985431883071721675371 : Int) * 1046550239840 + (1 : Int) * 1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080) * (1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080 : Int) = (-50212464372613637021040149598485085013374551716425482161875916260422590305825266558319136785585035704300552589733028077926159186416564542059 : Int) * 1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080 * 1046550239840 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) / ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2))))) + ((q11EdgeS001G019082F01LogUp - q11EdgeS001G019082F01LogDown) / q11EdgeS001G019082F01LogDown)) = N3.frac (-50212464372613637021040149598485085013374551716425482161875916260422590305825266558319136785585035704300552589733028077926159186416564542059) (1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G019082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (97001024022057999434336382667365819236759453516899151663823441522785030647582636433101474140595842190219439337443764314691377986961408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-50212464372613637021040149598485085013374551716425482161875916260422590305825266558319136785585035704300552589733028077926159186416564542059 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080) * (97001024022057999434336382667365819236759453516899151663823441522785030647582636433101474140595842190219439337443764314691377986961408000000000000000000000 : Int) = (264155311485705564750015201439081151708018654243751021547263334334379316613766603453288851760314505625266136941636968299305156255636584791441388348554215301 : Int) * 1017129457649534888148587067918157812720042807309360448550453290181958362963196105804758113484494258204515388226994326100418263640560453550080 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) / ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2))))) + ((q11EdgeS001G019082F01LogUp - q11EdgeS001G019082F01LogDown) / q11EdgeS001G019082F01LogDown)) + ((q11EdgeS001G019082F01LogK : Rat) * L2.hi)) = N3.frac (264155311485705564750015201439081151708018654243751021547263334334379316613766603453288851760314505625266136941636968299305156255636584791441388348554215301) (97001024022057999434336382667365819236759453516899151663823441522785030647582636433101474140595842190219439337443764314691377986961408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (291003072066173998303009148002097457710278360550697454991470324568355091942747909299304422421787526570658318012331292944074133960884224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994214127586 : Int) * 291003072066173998303009148002097457710278360550697454991470324568355091942747909299304422421787526570658318012331292944074133960884224000000000000000000000 ≤ (792465934456838634904453319970980646492107998715548400122184074721823005597185862022704959001689868216715954167635620146881217743457929112667688150932390257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202509089039259509022905471400839523801399897739350336850423629910837015255821604251214748267795046899359992388257424633069800332665836590419983596552978432 rfl
  have hInt115 : (792465934456838634904453319970980646492107998715548400122184074721823005597185862022704959001689868216715954167635620146881217743457929112667688150932390257 : Int) * 1099511627776 < ((2994214127586 : Int)+1) * 291003072066173998303009148002097457710278360550697454991470324568355091942747909299304422421787526570658318012331292944074133960884224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88493983026914489280103676601257933908878462811347118141046694657518076686926305048089674153992479671298325624073868311004333628218387409580016403447021567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) / ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2))))) + ((q11EdgeS001G019082F01LogK : Rat) * L2.lo))) = N3.frac (2994214127586) 1099511627776 := root129_rdn_cert (2994214127586 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (97001024022057999434336382667365819236759453516899151663823441522785030647582636433101474140595842190219439337443764314691377986961408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994214127588 : Int)-1) * 97001024022057999434336382667365819236759453516899151663823441522785030647582636433101474140595842190219439337443764314691377986961408000000000000000000000 < (264155311485705564750015201439081151708018654243751021547263334334379316613766603453288851760314505625266136941636968299305156255636584791441388348554215301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72411833554529134368520354867143886242543616938853384169020565634297055443996297169544873793653042058139254639835458004502003378003880416205721788875800575 rfl
  have hInt119 : (264155311485705564750015201439081151708018654243751021547263334334379316613766603453288851760314505625266136941636968299305156255636584791441388348554215301 : Int) * 1099511627776 ≤ (2994214127588 : Int) * 97001024022057999434336382667365819236759453516899151663823441522785030647582636433101474140595842190219439337443764314691377986961408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24589190467528865065816027800221932994215836578045767494802875888487975203586339263556600346942800132080184697608306310189374608957527583794278211124199424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) / ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2))))) + ((q11EdgeS001G019082F01LogUp - q11EdgeS001G019082F01LogDown) / q11EdgeS001G019082F01LogDown)) + ((q11EdgeS001G019082F01LogK : Rat) * L2.hi))) = N3.frac (2994214127588) 1099511627776 := root129_rup_cert (2994214127588 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G019082F01LogPositive.lo = N3.frac (1497107063793) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G019082F01LogPositive.hi = N3.frac (748553531897) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994214127586 : Int) * 549755813888 = (1497107063793 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) / ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2))))) + ((q11EdgeS001G019082F01LogK : Rat) * L2.lo))) = q11EdgeS001G019082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994214127588 : Int) * 274877906944 = (748553531897 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G019082F01LogY * q11EdgeS001G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F01LogY) * q11EdgeS001G019082F01LogP6) / ((1 : Rat) - (q11EdgeS001G019082F01LogY ^ 2))))) + ((q11EdgeS001G019082F01LogUp - q11EdgeS001G019082F01LogDown) / q11EdgeS001G019082F01LogDown)) + ((q11EdgeS001G019082F01LogK : Rat) * L2.hi))) = q11EdgeS001G019082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G019082F01LogValue : QI := ⟨((1497107063793 : Rat) / 549755813888), ((748553531897 : Rat) / 274877906944)⟩
theorem q11EdgeS001G019082F01LogValue_exact : logI q11EdgeS001G019082F01LogArgument = q11EdgeS001G019082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082F01LogArgument q11EdgeS001G019082F01LogK q11EdgeS001G019082F01LogPositive q11EdgeS001G019082F01LogValue q11EdgeS001G019082F01LogK_exact q11EdgeS001G019082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F01LogArgument = N3.frac (1493447174756357628817468124213218768735961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (1493447174756357628817468124213218768735961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1493447174756357628817468124213218768735960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082F01LogPositive.lo = N3.frac (1497107063793) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G019082F01LogPositive.hi = N3.frac (748553531897) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G019082F01LogValue.lo = N3.frac (1497107063793) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G019082F01LogValue.hi = N3.frac (748553531897) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497107063793 : Int) * 549755813888 = (1497107063793 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G019082F01LogPositive.lo = q11EdgeS001G019082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748553531897 : Int) * 274877906944 = (748553531897 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G019082F01LogPositive.hi = q11EdgeS001G019082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082F01AtanMagnitude : Rat := ((1221629703879210282469 : Rat) / 32680902012500000000)
def q11EdgeS001G019082F01AtanReduced : Rat := ((32680902012500000000 : Rat) / 1221629703879210282469)
def q11EdgeS001G019082F01AtanRatio : Rat := ((32680902012500000000 : Rat) / 1221629703879210282469)
def q11EdgeS001G019082F01AtanDown : Rat := ((14707006409 : Rat) / 549755813888)
def q11EdgeS001G019082F01AtanUp : Rat := ((29414012819 : Rat) / 1099511627776)
def q11EdgeS001G019082F01AtanIndex : Nat := 0
theorem q11EdgeS001G019082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082F01AtanArgument = q11EdgeS001G019082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082F01AtanArgument = N3.frac (1221629703879210282469) (32680902012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (0 : Int) * 32680902012500000000 ≤ (1221629703879210282469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221629703879210282469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082F01AtanMagnitude = N3.frac (1221629703879210282469) (32680902012500000000) := rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221629703879210282469 : Int) * 32680902012500000000 = (1221629703879210282469 : Int) * 32680902012500000000 := rfl
  have hBridge11 : q11EdgeS001G019082F01AtanArgument = q11EdgeS001G019082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082F01AtanMagnitude = q11EdgeS001G019082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G019082F01AtanMagnitude = N3.frac (1221629703879210282469) (32680902012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (1 : Int) * 32680902012500000000 < (1221629703879210282469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188948801866710282468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1221629703879210282469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221629703879210282469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32680902012500000000 * (1221629703879210282469 : Int) = (32680902012500000000 : Int) * 1 * (1221629703879210282469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082F01AtanMagnitude) = N3.frac (32680902012500000000) (1221629703879210282469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082F01AtanReduced = N3.frac (32680902012500000000) (1221629703879210282469) := rfl
  have hInt14 : (1221629703879210282469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1221629703879210282469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32680902012500000000 : Int) * 1221629703879210282469 = (32680902012500000000 : Int) * 1221629703879210282469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082F01AtanMagnitude) = q11EdgeS001G019082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082F01AtanIndex_exact : atIdx q11EdgeS001G019082F01AtanReduced = q11EdgeS001G019082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G019082F01AtanReduced = N3.frac (32680902012500000000) (1221629703879210282469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1221629703879210282469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1221629703879210282468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32680902012500000000 : Int) * 8 < (1 : Int) * 1221629703879210282469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 960182487779210282468 rfl
  have hBridge13 : q11EdgeS001G019082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082F01AtanIndex]
theorem q11EdgeS001G019082F01AtanRatio_exact : (q11EdgeS001G019082F01AtanReduced - (q11EdgeS001G019082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082F01AtanReduced * ((q11EdgeS001G019082F01AtanIndex : Rat) / 4)) = q11EdgeS001G019082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G019082F01AtanReduced = N3.frac (32680902012500000000) (1221629703879210282469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1221629703879210282469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1221629703879210282469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32680902012500000000 : Int) * 1 - (0 : Int) * 1221629703879210282469) * (1221629703879210282469 : Int) = (32680902012500000000 : Int) * 1221629703879210282469 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082F01AtanReduced - ((q11EdgeS001G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (32680902012500000000) (1221629703879210282469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1221629703879210282469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32680902012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1221629703879210282469 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082F01AtanReduced * ((q11EdgeS001G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082F01AtanReduced * ((q11EdgeS001G019082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1221629703879210282469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1221629703879210282469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32680902012500000000 : Int) * 1 * (1221629703879210282469 : Int) = (32680902012500000000 : Int) * 1221629703879210282469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082F01AtanReduced - ((q11EdgeS001G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082F01AtanReduced * ((q11EdgeS001G019082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32680902012500000000) (1221629703879210282469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082F01AtanRatio = N3.frac (32680902012500000000) (1221629703879210282469) := rfl
  have hInt35 : (1221629703879210282469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1221629703879210282469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32680902012500000000 : Int) * 1221629703879210282469 = (32680902012500000000 : Int) * 1221629703879210282469 := rfl
  have hBridge38 : ((q11EdgeS001G019082F01AtanReduced - ((q11EdgeS001G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082F01AtanReduced * ((q11EdgeS001G019082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082F01AtanDown_exact : rdn q11EdgeS001G019082F01AtanRatio = q11EdgeS001G019082F01AtanDown := by
  have hBridge1 : q11EdgeS001G019082F01AtanRatio = N3.frac (32680902012500000000) (1221629703879210282469) := rfl
  have hInt2 : 0 < (1221629703879210282469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29414012818 : Int) * 1221629703879210282469 ≤ (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199193726939433312358 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 < ((29414012818 : Int)+1) * 1221629703879210282469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022435976939776970110 rfl
  have hBridge5 : (rdn q11EdgeS001G019082F01AtanRatio) = N3.frac (29414012818) 1099511627776 := root129_rdn_cert (29414012818 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29414012818 : Int) * 549755813888 = (14707006409 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082F01AtanRatio) = q11EdgeS001G019082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082F01AtanUp_exact : rup q11EdgeS001G019082F01AtanRatio = q11EdgeS001G019082F01AtanUp := by
  have hBridge1 : q11EdgeS001G019082F01AtanRatio = N3.frac (32680902012500000000) (1221629703879210282469) := rfl
  have hInt2 : 0 < (1221629703879210282469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29414012819 : Int)-1) * 1221629703879210282469 < (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199193726939433312357 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 ≤ (29414012819 : Int) * 1221629703879210282469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1022435976939776970111 rfl
  have hBridge5 : (rup q11EdgeS001G019082F01AtanRatio) = N3.frac (29414012819) 1099511627776 := root129_rup_cert (29414012819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082F01AtanUp = N3.frac (29414012819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29414012819 : Int) * 1099511627776 = (29414012819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082F01AtanRatio) = q11EdgeS001G019082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082F01AtanH0 : Rat := ((8735705349687815905042029320079881286438377847720263127313379238845998418279971844041982374104735406816747683388541725717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G019082F01AtanH1 : Rat := ((9632836775779627409232595412257310924515743299084637083962697190682401562327464599241582874916603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G019082F01AtanH2 : Rat := ((19121866443768768895537776408729390527017556493185853893697275119239414517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G019082F01AtanH3 : Rat := ((9038010725485134538305344347080604169571903051679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G019082F01AtanH4 : Rat := ((3322599339602600926764455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G019082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082F01AtanP1 : Rat := ((216296037514367075281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G019082F01AtanP2 : Rat := ((46783975844416489157695410927129921228961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G019082F01AtanP3 : Rat := ((10119188594315152007372447258718733458769700125601582724413041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G019082F01AtanP4 : Rat := ((2188740395810945549721993486267477590921769889437992438365308376039428736585139521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G019082F01AtanP5 : Rat := ((473415874761534919570308009437113877075021289823004456556693863346391517504335289059701455864095280401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G019082F01AtanP6 : Rat := ((102397977807317862032858265208337232391529468724161551253618600935339489938967945606715140178170574192972466835977970867681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G019082F01AtanH6_exact : hsum (-q11EdgeS001G019082F01AtanDown ^ 2) 6 0 = q11EdgeS001G019082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge8 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (-216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082F01AtanH5_exact : hsum (-q11EdgeS001G019082F01AtanDown ^ 2) 5 1 = q11EdgeS001G019082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge8 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (-216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-216296037514367075281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH6)) = q11EdgeS001G019082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F01AtanDown ^ 2) 5 0 q11EdgeS001G019082F01AtanH6 q11EdgeS001G019082F01AtanH5 q11EdgeS001G019082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_53d1066ab9c2fd0e : q11EdgeS001G019082F01AtanH4 = N3.frac (3322599339602600926764455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanH4_exact : hsum (-q11EdgeS001G019082F01AtanDown ^ 2) 4 2 = q11EdgeS001G019082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge8 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (-216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F01AtanH4 = N3.frac (3322599339602600926764455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53d1066ab9c2fd0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-216296037514367075281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-216296037514367075281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH5) = N3.frac (-216296037514367075281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-216296037514367075281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322599339602600926764455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH5)) = N3.frac (3322599339602600926764455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322599339602600926764455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322599339602600926764455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH5)) = q11EdgeS001G019082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F01AtanDown ^ 2) 4 1 q11EdgeS001G019082F01AtanH5 q11EdgeS001G019082F01AtanH4 q11EdgeS001G019082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_32c6ced2b68be866 : q11EdgeS001G019082F01AtanH3 = N3.frac (9038010725485134538305344347080604169571903051679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanH3_exact : hsum (-q11EdgeS001G019082F01AtanDown ^ 2) 3 3 = q11EdgeS001G019082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge8 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (-216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F01AtanH3 = N3.frac (9038010725485134538305344347080604169571903051679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32c6ced2b68be866
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F01AtanH4 = N3.frac (3322599339602600926764455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53d1066ab9c2fd0e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-216296037514367075281 : Int) * (3322599339602600926764455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-718665071403895439993650764485287792739936855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH4) = N3.frac (-718665071403895439993650764485287792739936855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-718665071403895439993650764485287792739936855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038010725485134538305344347080604169571903051679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH4)) = N3.frac (9038010725485134538305344347080604169571903051679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038010725485134538305344347080604169571903051679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038010725485134538305344347080604169571903051679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH4)) = q11EdgeS001G019082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F01AtanDown ^ 2) 3 2 q11EdgeS001G019082F01AtanH4 q11EdgeS001G019082F01AtanH3 q11EdgeS001G019082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_906e3d9df979ec24 : q11EdgeS001G019082F01AtanH2 = N3.frac (19121866443768768895537776408729390527017556493185853893697275119239414517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanH2_exact : hsum (-q11EdgeS001G019082F01AtanDown ^ 2) 2 4 = q11EdgeS001G019082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge8 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (-216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F01AtanH2 = N3.frac (19121866443768768895537776408729390527017556493185853893697275119239414517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_906e3d9df979ec24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F01AtanH3 = N3.frac (9038010725485134538305344347080604169571903051679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32c6ced2b68be866
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-216296037514367075281 : Int) * (9038010725485134538305344347080604169571903051679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1954885906934784646273368300504805435383515534091527442648405826446799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH3) = N3.frac (-1954885906934784646273368300504805435383515534091527442648405826446799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1954885906934784646273368300504805435383515534091527442648405826446799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19121866443768768895537776408729390527017556493185853893697275119239414517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH3)) = N3.frac (19121866443768768895537776408729390527017556493185853893697275119239414517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19121866443768768895537776408729390527017556493185853893697275119239414517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19121866443768768895537776408729390527017556493185853893697275119239414517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH3)) = q11EdgeS001G019082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F01AtanDown ^ 2) 2 3 q11EdgeS001G019082F01AtanH3 q11EdgeS001G019082F01AtanH2 q11EdgeS001G019082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_712ddd0a9ca4380b : q11EdgeS001G019082F01AtanH1 = N3.frac (9632836775779627409232595412257310924515743299084637083962697190682401562327464599241582874916603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanH1_exact : hsum (-q11EdgeS001G019082F01AtanDown ^ 2) 1 5 = q11EdgeS001G019082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge8 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (-216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F01AtanH1 = N3.frac (9632836775779627409232595412257310924515743299084637083962697190682401562327464599241582874916603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_712ddd0a9ca4380b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F01AtanH2 = N3.frac (19121866443768768895537776408729390527017556493185853893697275119239414517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_906e3d9df979ec24
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-216296037514367075281 : Int) * (19121866443768768895537776408729390527017556493185853893697275119239414517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4135983941666126573068926124848030039427495141667405446806938359253841096909757307328103254277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH2) = N3.frac (-4135983941666126573068926124848030039427495141667405446806938359253841096909757307328103254277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4135983941666126573068926124848030039427495141667405446806938359253841096909757307328103254277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632836775779627409232595412257310924515743299084637083962697190682401562327464599241582874916603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH2)) = N3.frac (9632836775779627409232595412257310924515743299084637083962697190682401562327464599241582874916603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632836775779627409232595412257310924515743299084637083962697190682401562327464599241582874916603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632836775779627409232595412257310924515743299084637083962697190682401562327464599241582874916603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH2)) = q11EdgeS001G019082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F01AtanDown ^ 2) 1 4 q11EdgeS001G019082F01AtanH2 q11EdgeS001G019082F01AtanH1 q11EdgeS001G019082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_78e725e684c34cdc : q11EdgeS001G019082F01AtanH0 = N3.frac (8735705349687815905042029320079881286438377847720263127313379238845998418279971844041982374104735406816747683388541725717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanH0_exact : hsum (-q11EdgeS001G019082F01AtanDown ^ 2) 0 6 = q11EdgeS001G019082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge8 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (-216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F01AtanH0 = N3.frac (8735705349687815905042029320079881286438377847720263127313379238845998418279971844041982374104735406816747683388541725717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_78e725e684c34cdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F01AtanH1 = N3.frac (9632836775779627409232595412257310924515743299084637083962697190682401562327464599241582874916603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_712ddd0a9ca4380b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-216296037514367075281 : Int) * (9632836775779627409232595412257310924515743299084637083962697190682401562327464599241582874916603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2083544424623805072970612527966510976105132898154325770834306479532841767249581145245310578543485688530139741897790443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH1) = N3.frac (-2083544424623805072970612527966510976105132898154325770834306479532841767249581145245310578543485688530139741897790443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2083544424623805072970612527966510976105132898154325770834306479532841767249581145245310578543485688530139741897790443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735705349687815905042029320079881286438377847720263127313379238845998418279971844041982374104735406816747683388541725717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH1)) = N3.frac (8735705349687815905042029320079881286438377847720263127313379238845998418279971844041982374104735406816747683388541725717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735705349687815905042029320079881286438377847720263127313379238845998418279971844041982374104735406816747683388541725717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735705349687815905042029320079881286438377847720263127313379238845998418279971844041982374104735406816747683388541725717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082F01AtanDown ^ 2)) * q11EdgeS001G019082F01AtanH1)) = q11EdgeS001G019082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F01AtanDown ^ 2) 0 5 q11EdgeS001G019082F01AtanH1 q11EdgeS001G019082F01AtanH0 q11EdgeS001G019082F01AtanH1_exact hBridge33
theorem q11EdgeS001G019082F01AtanP0_exact : (q11EdgeS001G019082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G019082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aa5e609f99debd41 : q11EdgeS001G019082F01AtanP1 = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanP1_exact : (q11EdgeS001G019082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G019082F01AtanP1 = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa5e609f99debd41
  have hBridge2 : q11EdgeS001G019082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge10 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (216296037514367075281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F01AtanP0 * (q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216296037514367075281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (216296037514367075281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F01AtanP0 * (q11EdgeS001G019082F01AtanDown ^ 2)) = q11EdgeS001G019082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01AtanDown ^ 2) 0 q11EdgeS001G019082F01AtanP0 q11EdgeS001G019082F01AtanP1 q11EdgeS001G019082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4cee2b4a8198c04e : q11EdgeS001G019082F01AtanP2 = N3.frac (46783975844416489157695410927129921228961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanP2_exact : (q11EdgeS001G019082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G019082F01AtanP2 = N3.frac (46783975844416489157695410927129921228961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4cee2b4a8198c04e
  have hBridge2 : q11EdgeS001G019082F01AtanP1 = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aa5e609f99debd41
  have hBridge3 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge10 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216296037514367075281 : Int) * (216296037514367075281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (46783975844416489157695410927129921228961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F01AtanP1 * (q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (46783975844416489157695410927129921228961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46783975844416489157695410927129921228961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (46783975844416489157695410927129921228961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F01AtanP1 * (q11EdgeS001G019082F01AtanDown ^ 2)) = q11EdgeS001G019082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01AtanDown ^ 2) 1 q11EdgeS001G019082F01AtanP1 q11EdgeS001G019082F01AtanP2 q11EdgeS001G019082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d027594fc7395a84 : q11EdgeS001G019082F01AtanP3 = N3.frac (10119188594315152007372447258718733458769700125601582724413041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanP3_exact : (q11EdgeS001G019082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G019082F01AtanP3 = N3.frac (10119188594315152007372447258718733458769700125601582724413041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d027594fc7395a84
  have hBridge2 : q11EdgeS001G019082F01AtanP2 = N3.frac (46783975844416489157695410927129921228961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4cee2b4a8198c04e
  have hBridge3 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge10 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46783975844416489157695410927129921228961 : Int) * (216296037514367075281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10119188594315152007372447258718733458769700125601582724413041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F01AtanP2 * (q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (10119188594315152007372447258718733458769700125601582724413041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10119188594315152007372447258718733458769700125601582724413041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10119188594315152007372447258718733458769700125601582724413041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F01AtanP2 * (q11EdgeS001G019082F01AtanDown ^ 2)) = q11EdgeS001G019082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01AtanDown ^ 2) 2 q11EdgeS001G019082F01AtanP2 q11EdgeS001G019082F01AtanP3 q11EdgeS001G019082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8e55bd19a1966ce4 : q11EdgeS001G019082F01AtanP4 = N3.frac (2188740395810945549721993486267477590921769889437992438365308376039428736585139521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanP4_exact : (q11EdgeS001G019082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G019082F01AtanP4 = N3.frac (2188740395810945549721993486267477590921769889437992438365308376039428736585139521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e55bd19a1966ce4
  have hBridge2 : q11EdgeS001G019082F01AtanP3 = N3.frac (10119188594315152007372447258718733458769700125601582724413041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d027594fc7395a84
  have hBridge3 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge10 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10119188594315152007372447258718733458769700125601582724413041 : Int) * (216296037514367075281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2188740395810945549721993486267477590921769889437992438365308376039428736585139521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F01AtanP3 * (q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (2188740395810945549721993486267477590921769889437992438365308376039428736585139521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2188740395810945549721993486267477590921769889437992438365308376039428736585139521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2188740395810945549721993486267477590921769889437992438365308376039428736585139521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F01AtanP3 * (q11EdgeS001G019082F01AtanDown ^ 2)) = q11EdgeS001G019082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01AtanDown ^ 2) 3 q11EdgeS001G019082F01AtanP3 q11EdgeS001G019082F01AtanP4 q11EdgeS001G019082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be995c0ce05d2763 : q11EdgeS001G019082F01AtanP5 = N3.frac (473415874761534919570308009437113877075021289823004456556693863346391517504335289059701455864095280401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanP5_exact : (q11EdgeS001G019082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G019082F01AtanP5 = N3.frac (473415874761534919570308009437113877075021289823004456556693863346391517504335289059701455864095280401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be995c0ce05d2763
  have hBridge2 : q11EdgeS001G019082F01AtanP4 = N3.frac (2188740395810945549721993486267477590921769889437992438365308376039428736585139521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e55bd19a1966ce4
  have hBridge3 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge10 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2188740395810945549721993486267477590921769889437992438365308376039428736585139521 : Int) * (216296037514367075281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (473415874761534919570308009437113877075021289823004456556693863346391517504335289059701455864095280401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F01AtanP4 * (q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (473415874761534919570308009437113877075021289823004456556693863346391517504335289059701455864095280401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (473415874761534919570308009437113877075021289823004456556693863346391517504335289059701455864095280401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (473415874761534919570308009437113877075021289823004456556693863346391517504335289059701455864095280401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F01AtanP4 * (q11EdgeS001G019082F01AtanDown ^ 2)) = q11EdgeS001G019082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01AtanDown ^ 2) 4 q11EdgeS001G019082F01AtanP4 q11EdgeS001G019082F01AtanP5 q11EdgeS001G019082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_edcf1ea3faec4a06 : q11EdgeS001G019082F01AtanP6 = N3.frac (102397977807317862032858265208337232391529468724161551253618600935339489938967945606715140178170574192972466835977970867681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanP6_exact : (q11EdgeS001G019082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G019082F01AtanP6 = N3.frac (102397977807317862032858265208337232391529468724161551253618600935339489938967945606715140178170574192972466835977970867681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_edcf1ea3faec4a06
  have hBridge2 : q11EdgeS001G019082F01AtanP5 = N3.frac (473415874761534919570308009437113877075021289823004456556693863346391517504335289059701455864095280401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_be995c0ce05d2763
  have hBridge3 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14707006409 : Int) * (14707006409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (216296037514367075281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F01AtanDown ^ 2) = (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanDown) := pow_two q11EdgeS001G019082F01AtanDown
  have hBridge10 : (q11EdgeS001G019082F01AtanDown ^ 2) = N3.frac (216296037514367075281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (473415874761534919570308009437113877075021289823004456556693863346391517504335289059701455864095280401 : Int) * (216296037514367075281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (102397977807317862032858265208337232391529468724161551253618600935339489938967945606715140178170574192972466835977970867681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F01AtanP5 * (q11EdgeS001G019082F01AtanDown ^ 2)) = N3.frac (102397977807317862032858265208337232391529468724161551253618600935339489938967945606715140178170574192972466835977970867681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102397977807317862032858265208337232391529468724161551253618600935339489938967945606715140178170574192972466835977970867681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (102397977807317862032858265208337232391529468724161551253618600935339489938967945606715140178170574192972466835977970867681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F01AtanP5 * (q11EdgeS001G019082F01AtanDown ^ 2)) = q11EdgeS001G019082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F01AtanDown ^ 2) 5 q11EdgeS001G019082F01AtanP5 q11EdgeS001G019082F01AtanP6 q11EdgeS001G019082F01AtanP5_exact hBridge19
def q11EdgeS001G019082F01AtanSeries : QI := ⟨((504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231 : Rat) / (45045 * 2 ^ 507)), ((504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G019082F01AtanShifted : QI := ⟨((504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231 : Rat) / (45045 * 2 ^ 507)), ((504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G019082F01AtanPositive : QI := ⟨((555835223584043766781828741595883788451652136857651841502056381370737229089952996928495183105441062078132979305584685059696339111861000465155946832288640318730558343069971 : Rat) / (859165191650390625 * 2 ^ 507)), ((555835223584371171287186680710530122307129525586594509046693286564147533203010594989739238011414912648709099186216902162671597292115848451032954031444088823164300817743597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G019082F01AtanValue : QI := ⟨((1697701827193 : Rat) / 1099511627776), ((1697701827195 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c01eb51b0023bc01 : q11EdgeS001G019082F01AtanSeries.lo = N3.frac (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_232e27fe617df5c2 : q11EdgeS001G019082F01AtanSeries.hi = N3.frac (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanSeries_exact : atser q11EdgeS001G019082F01AtanRatio = q11EdgeS001G019082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082F01AtanRatio q11EdgeS001G019082F01AtanDown q11EdgeS001G019082F01AtanUp q11EdgeS001G019082F01AtanH0 q11EdgeS001G019082F01AtanP6 q11EdgeS001G019082F01AtanSeries
    q11EdgeS001G019082F01AtanDown_exact q11EdgeS001G019082F01AtanUp_exact q11EdgeS001G019082F01AtanH0_exact q11EdgeS001G019082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F01AtanDown = N3.frac (14707006409) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G019082F01AtanUp = N3.frac (29414012819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082F01AtanH0 = N3.frac (8735705349687815905042029320079881286438377847720263127313379238845998418279971844041982374104735406816747683388541725717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_78e725e684c34cdc
  have hBridge7 : q11EdgeS001G019082F01AtanP6 = N3.frac (102397977807317862032858265208337232391529468724161551253618600935339489938967945606715140178170574192972466835977970867681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_edcf1ea3faec4a06
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (14707006409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14707006409 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14707006409 : Int) * (8735705349687815905042029320079881286438377847720263127313379238845998418279971844041982374104735406816747683388541725717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (128476074564994294664665260624780726471608387789985535852564251417155640501647408666664983241023379265303130468131185997283839120253 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanH0) = N3.frac (128476074564994294664665260624780726471608387789985535852564251417155640501647408666664983241023379265303130468131185997283839120253) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14707006409 : Int) * (102397977807317862032858265208337232391529468724161551253618600935339489938967945606715140178170574192972466835977970867681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1505967715880863564017424275007637397015546293838608987438350748397651273123192594883522960037688036551256072517267969333799757967529 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanP6) = N3.frac (1505967715880863564017424275007637397015546293838608987438350748397651273123192594883522960037688036551256072517267969333799757967529) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1505967715880863564017424275007637397015546293838608987438350748397651273123192594883522960037688036551256072517267969333799757967529 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1505967715880863564017424275007637397015546293838608987438350748397651273123192594883522960037688036551256072517267969333799757967529 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanP6) / (13 : Rat)) = N3.frac (1505967715880863564017424275007637397015546293838608987438350748397651273123192594883522960037688036551256072517267969333799757967529) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((128476074564994294664665260624780726471608387789985535852564251417155640501647408666664983241023379265303130468131185997283839120253 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1505967715880863564017424275007637397015546293838608987438350748397651273123192594883522960037688036551256072517267969333799757967529 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanH0) - ((q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanP6) / (13 : Rat))) = N3.frac (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((128476074564994294664665260624780726471608387789985535852564251417155640501647408666664983241023379265303130468131185997283839120253 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1505967715880863564017424275007637397015546293838608987438350748397651273123192594883522960037688036551256072517267969333799757967529 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (504783642169156805288551077459439027694518524116126215789829261559839635048419913619940596515520444116668348813629444597788442301494957654170042577076281201 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanH0) + ((q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanP6) / (13 : Rat))) = N3.frac (504783642169156805288551077459439027694518524116126215789829261559839635048419913619940596515520444116668348813629444597788442301494957654170042577076281201) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29414012819 : Int) * 549755813888 - (14707006409 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G019082F01AtanUp - q11EdgeS001G019082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((504783642169156805288551077459439027694518524116126215789829261559839635048419913619940596515520444116668348813629444597788442301494957654170042577076281201 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanH0) + ((q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G019082F01AtanUp - q11EdgeS001G019082F01AtanDown)) = N3.frac (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082F01AtanSeries.lo = N3.frac (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c01eb51b0023bc01
  have hBridge52 : q11EdgeS001G019082F01AtanSeries.hi = N3.frac (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_232e27fe617df5c2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanH0) - ((q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanP6) / (13 : Rat))) = q11EdgeS001G019082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanH0) + ((q11EdgeS001G019082F01AtanDown * q11EdgeS001G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G019082F01AtanUp - q11EdgeS001G019082F01AtanDown)) = q11EdgeS001G019082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7a58e8d84075c029 : q11EdgeS001G019082F01AtanShifted.lo = N3.frac (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_489854f1b364a0d9 : q11EdgeS001G019082F01AtanShifted.hi = N3.frac (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanShifted_exact : atanS q11EdgeS001G019082F01AtanReduced = q11EdgeS001G019082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082F01AtanReduced q11EdgeS001G019082F01AtanRatio q11EdgeS001G019082F01AtanIndex q11EdgeS001G019082F01AtanSeries q11EdgeS001G019082F01AtanShifted
    q11EdgeS001G019082F01AtanIndex_exact q11EdgeS001G019082F01AtanRatio_exact q11EdgeS001G019082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F01AtanSeries.lo = N3.frac (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c01eb51b0023bc01
  have hBridge5 : q11EdgeS001G019082F01AtanSeries.hi = N3.frac (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_232e27fe617df5c2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082F01AtanSeries.lo) = N3.frac (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082F01AtanSeries.hi) = N3.frac (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082F01AtanShifted.lo = N3.frac (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a58e8d84075c029
  have hBridge17 : q11EdgeS001G019082F01AtanShifted.hi = N3.frac (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_489854f1b364a0d9
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082F01AtanSeries.lo) = q11EdgeS001G019082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082F01AtanSeries.hi) = q11EdgeS001G019082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f25ad78bf1e7b17e : q11EdgeS001G019082F01AtanPositive.lo = N3.frac (555835223584043766781828741595883788451652136857651841502056381370737229089952996928495183105441062078132979305584685059696339111861000465155946832288640318730558343069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2768b01057b9f2b4 : q11EdgeS001G019082F01AtanPositive.hi = N3.frac (555835223584371171287186680710530122307129525586594509046693286564147533203010594989739238011414912648709099186216902162671597292115848451032954031444088823164300817743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F01AtanPositive_exact : atanP q11EdgeS001G019082F01AtanMagnitude = q11EdgeS001G019082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082F01AtanMagnitude q11EdgeS001G019082F01AtanReduced q11EdgeS001G019082F01AtanShifted q11EdgeS001G019082F01AtanPositive
    q11EdgeS001G019082F01AtanReduced_exact q11EdgeS001G019082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F01AtanMagnitude = N3.frac (1221629703879210282469) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (1 : Int) * 32680902012500000000 < (1221629703879210282469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188948801866710282468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082F01AtanShifted.lo = N3.frac (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a58e8d84075c029
  have hBridge24 : q11EdgeS001G019082F01AtanShifted.hi = N3.frac (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_489854f1b364a0d9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (504783642186322230514257116285438056895694448950409126353347770530841920845090429974327357057307454420927991860613624787285971760519060933524722851932462961 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555835223584043766781828741595883788451652136857651841502056381370737229089952996928495183105441062078132979305584685059696339111861000465155946832288640318730558343069971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082F01AtanShifted.hi) = N3.frac (555835223584043766781828741595883788451652136857651841502056381370737229089952996928495183105441062078132979305584685059696339111861000465155946832288640318730558343069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (504783642169156805278114721188384643195877773890323288628511525743538074765472142933544873192776719434125534700568266504488237718950290626686810254361305231 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555835223584371171287186680710530122307129525586594509046693286564147533203010594989739238011414912648709099186216902162671597292115848451032954031444088823164300817743597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082F01AtanShifted.lo) = N3.frac (555835223584371171287186680710530122307129525586594509046693286564147533203010594989739238011414912648709099186216902162671597292115848451032954031444088823164300817743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082F01AtanPositive.lo = N3.frac (555835223584043766781828741595883788451652136857651841502056381370737229089952996928495183105441062078132979305584685059696339111861000465155946832288640318730558343069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f25ad78bf1e7b17e
  have hBridge46 : q11EdgeS001G019082F01AtanPositive.hi = N3.frac (555835223584371171287186680710530122307129525586594509046693286564147533203010594989739238011414912648709099186216902162671597292115848451032954031444088823164300817743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2768b01057b9f2b4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (555835223584043766781828741595883788451652136857651841502056381370737229089952996928495183105441062078132979305584685059696339111861000465155946832288640318730558343069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555835223584043766781828741595883788451652136857651841502056381370737229089952996928495183105441062078132979305584685059696339111861000465155946832288640318730558343069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082F01AtanShifted.hi) = q11EdgeS001G019082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (555835223584371171287186680710530122307129525586594509046693286564147533203010594989739238011414912648709099186216902162671597292115848451032954031444088823164300817743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555835223584371171287186680710530122307129525586594509046693286564147533203010594989739238011414912648709099186216902162671597292115848451032954031444088823164300817743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082F01AtanShifted.lo) = q11EdgeS001G019082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082F01AtanValue_exact : atanI q11EdgeS001G019082F01AtanArgument = q11EdgeS001G019082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082F01AtanArgument q11EdgeS001G019082F01AtanMagnitude q11EdgeS001G019082F01AtanPositive q11EdgeS001G019082F01AtanValue
    q11EdgeS001G019082F01AtanMagnitude_exact q11EdgeS001G019082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F01AtanArgument = N3.frac (1221629703879210282469) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (0 : Int) * 32680902012500000000 ≤ (1221629703879210282469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221629703879210282469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082F01AtanPositive.lo = N3.frac (555835223584043766781828741595883788451652136857651841502056381370737229089952996928495183105441062078132979305584685059696339111861000465155946832288640318730558343069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f25ad78bf1e7b17e
  have hBridge10 : q11EdgeS001G019082F01AtanPositive.hi = N3.frac (555835223584371171287186680710530122307129525586594509046693286564147533203010594989739238011414912648709099186216902162671597292115848451032954031444088823164300817743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2768b01057b9f2b4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1697701827193 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (555835223584043766781828741595883788451652136857651841502056381370737229089952996928495183105441062078132979305584685059696339111861000465155946832288640318730558343069971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 359814480965460482363043454810986880494634807537869951294101171798229753575007490392372984456522016573978520599762599446398991553797838075352912760106065742201263275114496 rfl
  have hInt13 : (555835223584043766781828741595883788451652136857651841502056381370737229089952996928495183105441062078132979305584685059696339111861000465155946832288640318730558343069971 : Int) * 1099511627776 < ((1697701827193 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 170577463938224997171706062058050686025937003169729961452684832361913561341546044924137879465172778711153927888629554114170851254426402399000143369134257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G019082F01AtanPositive.lo) = N3.frac (1697701827193) 1099511627776 := root129_rdn_cert (1697701827193 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1697701827195 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (555835223584371171287186680710530122307129525586594509046693286564147533203010594989739238011414912648709099186216902162671597292115848451032954031444088823164300817743597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 359814483163365524472319113924623564235642098380159038128098899166785667201851003225102929465270767289332688952264504871753360615808818072278797425919807210190240871350271 rfl
  have hInt17 : (555835223584371171287186680710530122307129525586594509046693286564147533203010594989739238011414912648709099186216902162671597292115848451032954031444088823164300817743597 : Int) * 1099511627776 ≤ (1697701827195 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 170575266033182887896046948421366945018646160880643127454957463805999934498033212194192870716422063356985575386724128759801789243446405473115477555392789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G019082F01AtanPositive.hi) = N3.frac (1697701827195) 1099511627776 := root129_rup_cert (1697701827195 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082F01AtanValue.lo = N3.frac (1697701827193) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G019082F01AtanValue.hi = N3.frac (1697701827195) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697701827193 : Int) * 1099511627776 = (1697701827193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082F01AtanPositive.lo) = q11EdgeS001G019082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697701827195 : Int) * 1099511627776 = (1697701827195 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082F01AtanPositive.hi) = q11EdgeS001G019082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082F01 : EV := ⟨⟨((108014097403 : Rat) / 68719476736), ((1728225558453 : Rat) / 1099511627776)⟩, ⟨((1497107063793 : Rat) / 1099511627776), ((748553531897 : Rat) / 549755813888)⟩, ⟨((1697701827193 : Rat) / 1099511627776), ((1697701827195 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G019082F01AtU_exact : edge q11EdgeS001G019082F01U q11EdgeS001G019082Y = q11EdgeS001G019082F01 := by
  refine q11Edge082_exact q11EdgeS001G019082F01U q11EdgeS001G019082Y q11EdgeS001G019082F01LogArgument q11EdgeS001G019082F01AtanArgument q11EdgeS001G019082F01LogValue q11EdgeS001G019082F01AtanValue q11EdgeS001G019082F01
    q11EdgeS001G019082F01LogArgument_exact q11EdgeS001G019082F01AtanArgument_exact q11EdgeS001G019082F01LogValue_exact q11EdgeS001G019082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F01U = N3.frac (1221629703879210282469) (313151729055571405000) := rfl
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
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (1221629703879210282469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221629703879210282469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082F01LogValue.lo = N3.frac (1497107063793) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G019082F01LogValue.hi = N3.frac (748553531897) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497107063793 : Int) * (1099511627776 : Int) = (1497107063793 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.lo) = N3.frac (1497107063793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748553531897 : Int) * (549755813888 : Int) = (748553531897 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.hi) = N3.frac (748553531897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082F01AtanValue.lo = N3.frac (1697701827193) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G019082F01AtanValue.hi = N3.frac (1697701827195) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497107063793 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (397595436017 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.lo) - (1 : Rat)) = N3.frac (397595436017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1221629703879210282469 : Int) * (397595436017 : Int) * (344313967354760230673349345280000 : Int) = (485714394765173208559891786285973 : Int) * 313151729055571405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.lo) - (1 : Rat))) = N3.frac (485714394765173208559891786285973) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (1697701827193 : Int) * (2151962295967251441708433408 : Int) = (346765169130854005786953125 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082F01AtanValue.lo) = N3.frac (346765169130854005786953125) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((485714394765173208559891786285973 : Int) * 2151962295967251441708433408 + (346765169130854005786953125 : Int) * 344313967354760230673349345280000) * (344313967354760230673349345280000 : Int) = (541196821826109849485804286285973 : Int) * 344313967354760230673349345280000 * 2151962295967251441708433408 := rfl
  have hBridge57 : ((q11EdgeS001G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F01AtanValue.lo)) = N3.frac (541196821826109849485804286285973) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748553531897 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (198797718009 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.hi) - (1 : Rat)) = N3.frac (198797718009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1221629703879210282469 : Int) * (198797718009 : Int) * (172156983677380115336674672640000 : Int) = (242857197383197419131885498284221 : Int) * 313151729055571405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.hi) - (1 : Rat))) = N3.frac (242857197383197419131885498284221) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (1697701827195 : Int) * (2151962295967251441708433408 : Int) = (346765169131262517062109375 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082F01AtanValue.hi) = N3.frac (346765169131262517062109375) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((242857197383197419131885498284221 : Int) * 2151962295967251441708433408 + (346765169131262517062109375 : Int) * 172156983677380115336674672640000) * (172156983677380115336674672640000 : Int) = (270598410913698420496854248284221 : Int) * 172156983677380115336674672640000 * 2151962295967251441708433408 := rfl
  have hBridge77 : ((q11EdgeS001G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F01AtanValue.hi)) = N3.frac (270598410913698420496854248284221) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344313967354760230673349345280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1728225558448 : Int) * 344313967354760230673349345280000 ≤ (541196821826109849485804286285973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96944439332556101724913740546048 rfl
  have hInt80 : (541196821826109849485804286285973 : Int) * 1099511627776 < ((1728225558448 : Int)+1) * 344313967354760230673349345280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247369528022204128948435604733951 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F01AtanValue.lo))) = N3.frac (1728225558448) 1099511627776 := root129_rdn_cert (1728225558448 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172156983677380115336674672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1728225558453 : Int)-1) * 172156983677380115336674672640000 < (270598410913698420496854248284221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67375348851581098496401652842495 rfl
  have hInt84 : (270598410913698420496854248284221 : Int) * 1099511627776 ≤ (1728225558453 : Int) * 172156983677380115336674672640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104781634825799016840273019797504 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F01AtanValue.hi))) = N3.frac (1728225558453) 1099511627776 := root129_rup_cert (1728225558453 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082F01.g.lo = N3.frac (108014097403) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1728225558448 : Int) * 68719476736 = (108014097403 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F01AtanValue.lo))) = q11EdgeS001G019082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082F01.g.hi = N3.frac (1728225558453) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1728225558453 : Int) * 1099511627776 = (1728225558453 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F01AtanValue.hi))) = q11EdgeS001G019082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082F01.l.lo = N3.frac (1497107063793) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497107063793 : Int) * 1099511627776 = (1497107063793 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.lo) = q11EdgeS001G019082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082F01.l.hi = N3.frac (748553531897) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748553531897 : Int) * 549755813888 = (748553531897 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F01LogValue.hi) = q11EdgeS001G019082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082F01.a.lo = N3.frac (1697701827193) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1697701827193 : Int) * 1099511627776 = (1697701827193 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G019082F01AtanValue.lo = q11EdgeS001G019082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082F01.a.hi = N3.frac (1697701827195) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1697701827195 : Int) * 1099511627776 = (1697701827195 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G019082F01AtanValue.hi = q11EdgeS001G019082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082F01_exact : edge (q11EdgeS001G019082X + frequencyEdge 1) q11EdgeS001G019082Y = q11EdgeS001G019082F01 := by
  rw [q11EdgeS001G019082F01U_exact]
  exact q11EdgeS001G019082F01AtU_exact

end Li2Lean.P0.Q11Data
end
