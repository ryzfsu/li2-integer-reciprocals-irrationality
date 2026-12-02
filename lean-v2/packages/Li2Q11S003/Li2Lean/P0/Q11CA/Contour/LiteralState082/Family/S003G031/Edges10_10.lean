/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G031.Coordinates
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
def q11EdgeS003G031082F01U : Rat := ((4947635607666480245221 : Rat) / 1297885322022877645000)
def q11EdgeS003G031082F01LogArgument : Rat := ((24792992377774477057359843285563844293338841 : Rat) / 1684506309122428803295376766640746025000000)
def q11EdgeS003G031082F01AtanArgument : Rat := ((4947635607666480245221 : Rat) / 560262680825000000000)
theorem q11EdgeS003G031082F01U_exact : q11EdgeS003G031082X + frequencyEdge 1 = q11EdgeS003G031082F01U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 2 + (3 : Int) * 1297885322022877645000) * (1297885322022877645000 : Int) = (4947635607666480245221 : Int) * 1297885322022877645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G031082X + frequencyEdge 1) = N3.frac (4947635607666480245221) (1297885322022877645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082F01U = N3.frac (4947635607666480245221) (1297885322022877645000) := rfl
  have hInt9 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4947635607666480245221 : Int) * 1297885322022877645000 = (4947635607666480245221 : Int) * 1297885322022877645000 := rfl
  have hBridge12 : (q11EdgeS003G031082X + frequencyEdge 1) = q11EdgeS003G031082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082F01LogArgument_exact : q11EdgeS003G031082F01U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082F01LogArgument := by
  have hBridge1 : q11EdgeS003G031082F01U = N3.frac (4947635607666480245221) (1297885322022877645000) := rfl
  have hInt2 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4947635607666480245221 : Int) * (4947635607666480245221 : Int) * (1684506309122428803295376766640746025000000 : Int) = (24479098106249261234679218285563844293338841 : Int) * 1297885322022877645000 * 1297885322022877645000 := rfl
  have hBridge6 : (q11EdgeS003G031082F01U * q11EdgeS003G031082F01U) = N3.frac (24479098106249261234679218285563844293338841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01U ^ 2) = (q11EdgeS003G031082F01U * q11EdgeS003G031082F01U) := pow_two q11EdgeS003G031082F01U
  have hBridge8 : (q11EdgeS003G031082F01U ^ 2) = N3.frac (24479098106249261234679218285563844293338841) (1684506309122428803295376766640746025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt10 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112052536165000000 : Int) * (112052536165000000 : Int) * (67380252364897152131815070665629841 : Int) = (12555770861008632907225000000000000 : Int) * 259577064404575529 * 259577064404575529 := rfl
  have hBridge14 : (q11EdgeS003G031082Y * q11EdgeS003G031082Y) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G031082Y ^ 2) = (q11EdgeS003G031082Y * q11EdgeS003G031082Y) := pow_two q11EdgeS003G031082Y
  have hBridge16 : (q11EdgeS003G031082Y ^ 2) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := hBridge15.trans hBridge14
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((24479098106249261234679218285563844293338841 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 1684506309122428803295376766640746025000000) * (1684506309122428803295376766640746025000000 : Int) = (24792992377774477057359843285563844293338841 : Int) * 1684506309122428803295376766640746025000000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082F01U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (24792992377774477057359843285563844293338841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082F01LogArgument = N3.frac (24792992377774477057359843285563844293338841) (1684506309122428803295376766640746025000000) := rfl
  have hInt23 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24792992377774477057359843285563844293338841 : Int) * 1684506309122428803295376766640746025000000 = (24792992377774477057359843285563844293338841 : Int) * 1684506309122428803295376766640746025000000 := rfl
  have hBridge26 : ((q11EdgeS003G031082F01U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082F01AtanArgument_exact : q11EdgeS003G031082F01U / q11EdgeS003G031082Y = q11EdgeS003G031082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G031082F01U = N3.frac (4947635607666480245221) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4947635607666480245221 : Int) * 259577064404575529 * (560262680825000000000 : Int) = (4947635607666480245221 : Int) * 1297885322022877645000 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082F01U / q11EdgeS003G031082Y) = N3.frac (4947635607666480245221) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082F01AtanArgument = N3.frac (4947635607666480245221) (560262680825000000000) := rfl
  have hInt10 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4947635607666480245221 : Int) * 560262680825000000000 = (4947635607666480245221 : Int) * 560262680825000000000 := rfl
  have hBridge13 : (q11EdgeS003G031082F01U / q11EdgeS003G031082Y) = q11EdgeS003G031082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082F01LogK : Int := 4
def q11EdgeS003G031082F01LogDown : Rat := ((1011430740089 : Rat) / 1099511627776)
def q11EdgeS003G031082F01LogUp : Rat := ((505715370045 : Rat) / 549755813888)
def q11EdgeS003G031082F01LogY : Rat := ((-88080887687 : Rat) / 2110942367865)
theorem q11EdgeS003G031082F01LogK_exact : logRed q11EdgeS003G031082F01LogArgument = q11EdgeS003G031082F01LogK := by
  have hBridge1 : q11EdgeS003G031082F01LogArgument = N3.frac (24792992377774477057359843285563844293338841) (1684506309122428803295376766640746025000000) := rfl
  have hInt2 : (1684506309122428803295376766640746025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-587913083129388184071657048814399553937239 : Int) * 24792992377774477057359843285563844293338841 + (8653054316201691745747803956126396182553627 : Int) * 1684506309122428803295376766640746025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082F01LogArgument.num = (24792992377774477057359843285563844293338841 : Int) ∧ q11EdgeS003G031082F01LogArgument.den = (1684506309122428803295376766640746025000000 : Nat) := N3.canonical hInt2 (-587913083129388184071657048814399553937239) (8653054316201691745747803956126396182553627) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24792992377774477057359843285563844293338841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24792992377774477057359843285563844293338841 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24792992377774477057359843285563844293338841 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1684506309122428803295376766640746025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1684506309122428803295376766640746025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1684506309122428803295376766640746025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26952100945958860852726028266251936400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24792992377774477057359843285563844293338841 : Int) * 1 * (26952100945958860852726028266251936400000000 : Int) = (24792992377774477057359843285563844293338841 : Int) * 1684506309122428803295376766640746025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082F01LogArgument / pow2z (4 : Int)) = N3.frac (24792992377774477057359843285563844293338841) (26952100945958860852726028266251936400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (26952100945958860852726028266251936400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26952100945958860852726028266251936399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24792992377774477057359843285563844293338841 : Int) * 3 ≤ (4 : Int) * 26952100945958860852726028266251936400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33429426650512012238824583208316212719983477 rfl
  have hBridge42 : (q11EdgeS003G031082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26952100945958860852726028266251936400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26952100945958860852726028266251936399999999 rfl
  have hInt45 : (2 : Int) * 26952100945958860852726028266251936400000000 ≤ (24792992377774477057359843285563844293338841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20474775241405709466627473324187660080016523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G031082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G031082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24792992377774477057359843285563844293338841 : Int) - (Nat.log2 1684506309122428803295376766640746025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G031082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G031082F01LogDown_exact : rdn (q11EdgeS003G031082F01LogArgument / pow2z q11EdgeS003G031082F01LogK) = q11EdgeS003G031082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G031082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F01LogArgument = N3.frac (24792992377774477057359843285563844293338841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26952100945958860852726028266251936400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24792992377774477057359843285563844293338841 : Int) * 1 * (26952100945958860852726028266251936400000000 : Int) = (24792992377774477057359843285563844293338841 : Int) * 1684506309122428803295376766640746025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F01LogArgument / pow2z q11EdgeS003G031082F01LogK) = N3.frac (24792992377774477057359843285563844293338841) (26952100945958860852726028266251936400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26952100945958860852726028266251936400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1011430740089 : Int) * 26952100945958860852726028266251936400000000 ≤ (24792992377774477057359843285563844293338841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168367544831409397836865759839162235247616 rfl
  have hInt18 : (24792992377774477057359843285563844293338841 : Int) * 1099511627776 < ((1011430740089 : Int)+1) * 26952100945958860852726028266251936400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26783733401127451454889162506412774164752383 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082F01LogArgument / pow2z q11EdgeS003G031082F01LogK)) = N3.frac (1011430740089) 1099511627776 := root129_rdn_cert (1011430740089 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082F01LogDown = N3.frac (1011430740089) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1011430740089 : Int) * 1099511627776 = (1011430740089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082F01LogArgument / pow2z q11EdgeS003G031082F01LogK)) = q11EdgeS003G031082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082F01LogUp_exact : rup (q11EdgeS003G031082F01LogArgument / pow2z q11EdgeS003G031082F01LogK) = q11EdgeS003G031082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G031082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F01LogArgument = N3.frac (24792992377774477057359843285563844293338841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26952100945958860852726028266251936400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24792992377774477057359843285563844293338841 : Int) * 1 * (26952100945958860852726028266251936400000000 : Int) = (24792992377774477057359843285563844293338841 : Int) * 1684506309122428803295376766640746025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F01LogArgument / pow2z q11EdgeS003G031082F01LogK) = N3.frac (24792992377774477057359843285563844293338841) (26952100945958860852726028266251936400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26952100945958860852726028266251936400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1011430740090 : Int)-1) * 26952100945958860852726028266251936400000000 < (24792992377774477057359843285563844293338841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168367544831409397836865759839162235247615 rfl
  have hInt18 : (24792992377774477057359843285563844293338841 : Int) * 1099511627776 ≤ (1011430740090 : Int) * 26952100945958860852726028266251936400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26783733401127451454889162506412774164752384 rfl
  have hBridge19 : (rup (q11EdgeS003G031082F01LogArgument / pow2z q11EdgeS003G031082F01LogK)) = N3.frac (1011430740090) 1099511627776 := root129_rup_cert (1011430740090 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082F01LogUp = N3.frac (505715370045) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1011430740090 : Int) * 549755813888 = (505715370045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082F01LogArgument / pow2z q11EdgeS003G031082F01LogK)) = q11EdgeS003G031082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082F01LogY_exact : logCoordinate q11EdgeS003G031082F01LogDown = q11EdgeS003G031082F01LogY := by
  have hBridge1 : q11EdgeS003G031082F01LogDown = N3.frac (1011430740089) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1011430740089 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-88080887687 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082F01LogDown - (1 : Rat)) = N3.frac (-88080887687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1011430740089 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2110942367865 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082F01LogDown + (1 : Rat)) = N3.frac (2110942367865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-88080887687 : Int) * 1099511627776 * (2110942367865 : Int) = (-88080887687 : Int) * 1099511627776 * (2110942367865 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082F01LogDown - (1 : Rat)) / (q11EdgeS003G031082F01LogDown + (1 : Rat))) = N3.frac (-88080887687) (2110942367865) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082F01LogDown = ((q11EdgeS003G031082F01LogDown - (1 : Rat)) / (q11EdgeS003G031082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082F01LogDown = N3.frac (-88080887687) (2110942367865) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt23 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-88080887687 : Int) * 2110942367865 = (-88080887687 : Int) * 2110942367865 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082F01LogDown = q11EdgeS003G031082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082F01LogH0 : Rat := ((135365104620342054299596682180309373401204290570060190515004188704313448880310081295844942833891188723032348940757698928667868 : Rat) / 135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125)
def q11EdgeS003G031082F01LogH1 : Rat := ((10130584109435016604943715244268709443922335830314237638953003199471832359163165822660552534066984847 : Rat) / 30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125)
def q11EdgeS003G031082F01LogH2 : Rat := ((1364330119471356682993170449490161365444772385343515557100897090687504817888 : Rat) / 6813166217599893277099022712487005385985385836479440122311642400188675828125)
def q11EdgeS003G031082F01LogH3 : Rat := ((218719109523919570775134605022344501500641778419927 : Rat) / 1528960378652037823952802470832883132431944631598125)
def q11EdgeS003G031082F01LogH4 : Rat := ((5454075407767110222792244 : Rat) / 49016854484922422831240475)
def q11EdgeS003G031082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082F01LogP1 : Rat := ((7758242775729908209969 : Rat) / 4456077680447492984658225)
def q11EdgeS003G031082F01LogP2 : Rat := ((60190330967165310818343120442930149790980961 : Rat) / 19856628294182309401984447673154326395220060150625)
def q11EdgeS003G031082F01LogP3 : Rat := ((466971200394802451620725152180845972018490716896042727744069400209 : Rat) / 88482678150647964637649645616714355662147868006226495094956394807645140625)
def q11EdgeS003G031082F01LogP4 : Rat := ((3622875941936899380826023395721679974530364170767414339550352564537471449437258664483521 : Rat) / 394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625)
def q11EdgeS003G031082F01LogP5 : Rat := ((28107151103897636020914386547647476750646108209110090128570455970141299290089784183619619268978377369008420849 : Rat) / 1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625)
def q11EdgeS003G031082F01LogP6 : Rat := ((218062101998162749348412914173879545479273749078300191326688383333005469528515662320705509376561602166142397722692732213381009243681 : Rat) / 7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625)
theorem q11EdgeS003G031082F01LogH6_exact : hsum (q11EdgeS003G031082F01LogY ^ 2) 6 0 = q11EdgeS003G031082F01LogH6 := by
  have hBridge1 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt2 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge6 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge8 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082F01LogH5_exact : hsum (q11EdgeS003G031082F01LogY ^ 2) 5 1 = q11EdgeS003G031082F01LogH5 := by
  have hBridge1 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt2 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge6 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge8 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7758242775729908209969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4456077680447492984658225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH6)) = q11EdgeS003G031082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 5 0 q11EdgeS003G031082F01LogH6 q11EdgeS003G031082F01LogH5 q11EdgeS003G031082F01LogH6_exact hBridge32
theorem q11EdgeS003G031082F01LogH4_exact : hsum (q11EdgeS003G031082F01LogY ^ 2) 4 2 = q11EdgeS003G031082F01LogH4 := by
  have hBridge1 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt2 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge6 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge8 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F01LogH4 = N3.frac (5454075407767110222792244) (49016854484922422831240475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49016854484922422831240475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7758242775729908209969 : Int) * (1 : Int) * (49016854484922422831240475 : Int) = (7758242775729908209969 : Int) * 4456077680447492984658225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH5) = N3.frac (7758242775729908209969) (49016854484922422831240475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49016854484922422831240475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49016854484922422831240475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49016854484922422831240475 + (7758242775729908209969 : Int) * 9) * (49016854484922422831240475 : Int) = (5454075407767110222792244 : Int) * 9 * 49016854484922422831240475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH5)) = N3.frac (5454075407767110222792244) (49016854484922422831240475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49016854484922422831240475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49016854484922422831240475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5454075407767110222792244 : Int) * 49016854484922422831240475 = (5454075407767110222792244 : Int) * 49016854484922422831240475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH5)) = q11EdgeS003G031082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 4 1 q11EdgeS003G031082F01LogH5 q11EdgeS003G031082F01LogH4 q11EdgeS003G031082F01LogH5_exact hBridge32
theorem q11EdgeS003G031082F01LogH3_exact : hsum (q11EdgeS003G031082F01LogY ^ 2) 3 3 = q11EdgeS003G031082F01LogH3 := by
  have hBridge1 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt2 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge6 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge8 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F01LogH3 = N3.frac (218719109523919570775134605022344501500641778419927) (1528960378652037823952802470832883132431944631598125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F01LogH4 = N3.frac (5454075407767110222792244) (49016854484922422831240475) := rfl
  have hInt19 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49016854484922422831240475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218422911236005403421828924404697590347420661656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7758242775729908209969 : Int) * (5454075407767110222792244 : Int) * (218422911236005403421828924404697590347420661656875 : Int) = (42314041130595336186525802520987307603016680436 : Int) * 4456077680447492984658225 * 49016854484922422831240475 := rfl
  have hBridge23 : ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH4) = N3.frac (42314041130595336186525802520987307603016680436) (218422911236005403421828924404697590347420661656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (218422911236005403421828924404697590347420661656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1528960378652037823952802470832883132431944631598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 218422911236005403421828924404697590347420661656875 + (42314041130595336186525802520987307603016680436 : Int) * 7) * (1528960378652037823952802470832883132431944631598125 : Int) = (218719109523919570775134605022344501500641778419927 : Int) * 7 * 218422911236005403421828924404697590347420661656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH4)) = N3.frac (218719109523919570775134605022344501500641778419927) (1528960378652037823952802470832883132431944631598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1528960378652037823952802470832883132431944631598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1528960378652037823952802470832883132431944631598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (218719109523919570775134605022344501500641778419927 : Int) * 1528960378652037823952802470832883132431944631598125 = (218719109523919570775134605022344501500641778419927 : Int) * 1528960378652037823952802470832883132431944631598125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH4)) = q11EdgeS003G031082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 3 2 q11EdgeS003G031082F01LogH4 q11EdgeS003G031082F01LogH3 q11EdgeS003G031082F01LogH4_exact hBridge32
theorem q11EdgeS003G031082F01LogH2_exact : hsum (q11EdgeS003G031082F01LogY ^ 2) 2 4 = q11EdgeS003G031082F01LogH2 := by
  have hBridge1 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt2 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge6 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge8 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F01LogH2 = N3.frac (1364330119471356682993170449490161365444772385343515557100897090687504817888) (6813166217599893277099022712487005385985385836479440122311642400188675828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F01LogH3 = N3.frac (218719109523919570775134605022344501500641778419927) (1528960378652037823952802470832883132431944631598125) := rfl
  have hInt19 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1528960378652037823952802470832883132431944631598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6813166217599893277099022712487005385985385836479440122311642400188675828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7758242775729908209969 : Int) * (218719109523919570775134605022344501500641778419927 : Int) * (6813166217599893277099022712487005385985385836479440122311642400188675828125 : Int) = (1696875951378027573365906992760288247695218047627532638568610649769652263 : Int) * 4456077680447492984658225 * 1528960378652037823952802470832883132431944631598125 := rfl
  have hBridge23 : ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH3) = N3.frac (1696875951378027573365906992760288247695218047627532638568610649769652263) (6813166217599893277099022712487005385985385836479440122311642400188675828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6813166217599893277099022712487005385985385836479440122311642400188675828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6813166217599893277099022712487005385985385836479440122311642400188675828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6813166217599893277099022712487005385985385836479440122311642400188675828125 + (1696875951378027573365906992760288247695218047627532638568610649769652263 : Int) * 5) * (6813166217599893277099022712487005385985385836479440122311642400188675828125 : Int) = (1364330119471356682993170449490161365444772385343515557100897090687504817888 : Int) * 5 * 6813166217599893277099022712487005385985385836479440122311642400188675828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH3)) = N3.frac (1364330119471356682993170449490161365444772385343515557100897090687504817888) (6813166217599893277099022712487005385985385836479440122311642400188675828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6813166217599893277099022712487005385985385836479440122311642400188675828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6813166217599893277099022712487005385985385836479440122311642400188675828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1364330119471356682993170449490161365444772385343515557100897090687504817888 : Int) * 6813166217599893277099022712487005385985385836479440122311642400188675828125 = (1364330119471356682993170449490161365444772385343515557100897090687504817888 : Int) * 6813166217599893277099022712487005385985385836479440122311642400188675828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH3)) = q11EdgeS003G031082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 2 3 q11EdgeS003G031082F01LogH3 q11EdgeS003G031082F01LogH2 q11EdgeS003G031082F01LogH3_exact hBridge32
theorem q11EdgeS003G031082F01LogH1_exact : hsum (q11EdgeS003G031082F01LogY ^ 2) 1 5 = q11EdgeS003G031082F01LogH1 := by
  have hBridge1 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt2 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge6 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge8 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F01LogH1 = N3.frac (10130584109435016604943715244268709443922335830314237638953003199471832359163165822660552534066984847) (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F01LogH2 = N3.frac (1364330119471356682993170449490161365444772385343515557100897090687504817888) (6813166217599893277099022712487005385985385836479440122311642400188675828125) := rfl
  have hInt19 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6813166217599893277099022712487005385985385836479440122311642400188675828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7758242775729908209969 : Int) * (1364330119471356682993170449490161365444772385343515557100897090687504817888 : Int) * (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 : Int) = (10584804293099375560589859883152017274885510831039600127292862531289873638745063260379693411125472 : Int) * 4456077680447492984658225 * 6813166217599893277099022712487005385985385836479440122311642400188675828125 := rfl
  have hBridge23 : ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH2) = N3.frac (10584804293099375560589859883152017274885510831039600127292862531289873638745063260379693411125472) (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 + (10584804293099375560589859883152017274885510831039600127292862531289873638745063260379693411125472 : Int) * 3) * (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 : Int) = (10130584109435016604943715244268709443922335830314237638953003199471832359163165822660552534066984847 : Int) * 3 * 30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH2)) = N3.frac (10130584109435016604943715244268709443922335830314237638953003199471832359163165822660552534066984847) (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10130584109435016604943715244268709443922335830314237638953003199471832359163165822660552534066984847 : Int) * 30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 = (10130584109435016604943715244268709443922335830314237638953003199471832359163165822660552534066984847 : Int) * 30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH2)) = q11EdgeS003G031082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 1 4 q11EdgeS003G031082F01LogH2 q11EdgeS003G031082F01LogH1 q11EdgeS003G031082F01LogH2_exact hBridge32
theorem q11EdgeS003G031082F01LogH0_exact : hsum (q11EdgeS003G031082F01LogY ^ 2) 0 6 = q11EdgeS003G031082F01LogH0 := by
  have hBridge1 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt2 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge6 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge8 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F01LogH0 = N3.frac (135365104620342054299596682180309373401204290570060190515004188704313448880310081295844942833891188723032348940757698928667868) (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F01LogH1 = N3.frac (10130584109435016604943715244268709443922335830314237638953003199471832359163165822660552534066984847) (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125) := rfl
  have hInt19 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7758242775729908209969 : Int) * (10130584109435016604943715244268709443922335830314237638953003199471832359163165822660552534066984847 : Int) * (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 : Int) = (78595530980948423420567717049547334031825360913310177674202132158677298689132051293296399635350409752521550226214817339743 : Int) * 4456077680447492984658225 * 30359997915425751688149376153156672279942350958449594116477131010821627456573262278200518521967578125 := rfl
  have hBridge23 : ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH1) = N3.frac (78595530980948423420567717049547334031825360913310177674202132158677298689132051293296399635350409752521550226214817339743) (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 + (78595530980948423420567717049547334031825360913310177674202132158677298689132051293296399635350409752521550226214817339743 : Int) * 1) * (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 : Int) = (135365104620342054299596682180309373401204290570060190515004188704313448880310081295844942833891188723032348940757698928667868 : Int) * 1 * 135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH1)) = N3.frac (135365104620342054299596682180309373401204290570060190515004188704313448880310081295844942833891188723032348940757698928667868) (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135365104620342054299596682180309373401204290570060190515004188704313448880310081295844942833891188723032348940757698928667868 : Int) * 135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 = (135365104620342054299596682180309373401204290570060190515004188704313448880310081295844942833891188723032348940757698928667868 : Int) * 135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082F01LogY ^ 2) * q11EdgeS003G031082F01LogH1)) = q11EdgeS003G031082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 0 5 q11EdgeS003G031082F01LogH1 q11EdgeS003G031082F01LogH0 q11EdgeS003G031082F01LogH1_exact hBridge32
theorem q11EdgeS003G031082F01LogP0_exact : (q11EdgeS003G031082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082F01LogP0 := by
  have hBridge1 : q11EdgeS003G031082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082F01LogP1_exact : (q11EdgeS003G031082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082F01LogP1 := by
  have hBridge1 : q11EdgeS003G031082F01LogP1 = N3.frac (7758242775729908209969) (4456077680447492984658225) := rfl
  have hBridge2 : q11EdgeS003G031082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt4 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge8 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge10 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7758242775729908209969 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 1 * 4456077680447492984658225 := rfl
  have hBridge15 : (q11EdgeS003G031082F01LogP0 * (q11EdgeS003G031082F01LogY ^ 2)) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7758242775729908209969 : Int) * 4456077680447492984658225 = (7758242775729908209969 : Int) * 4456077680447492984658225 := rfl
  have hBridge19 : (q11EdgeS003G031082F01LogP0 * (q11EdgeS003G031082F01LogY ^ 2)) = q11EdgeS003G031082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 0 q11EdgeS003G031082F01LogP0 q11EdgeS003G031082F01LogP1 q11EdgeS003G031082F01LogP0_exact hBridge19
theorem q11EdgeS003G031082F01LogP2_exact : (q11EdgeS003G031082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082F01LogP2 := by
  have hBridge1 : q11EdgeS003G031082F01LogP2 = N3.frac (60190330967165310818343120442930149790980961) (19856628294182309401984447673154326395220060150625) := rfl
  have hBridge2 : q11EdgeS003G031082F01LogP1 = N3.frac (7758242775729908209969) (4456077680447492984658225) := rfl
  have hBridge3 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt4 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge8 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge10 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge9.trans hBridge8
  have hInt11 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19856628294182309401984447673154326395220060150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7758242775729908209969 : Int) * (7758242775729908209969 : Int) * (19856628294182309401984447673154326395220060150625 : Int) = (60190330967165310818343120442930149790980961 : Int) * 4456077680447492984658225 * 4456077680447492984658225 := rfl
  have hBridge15 : (q11EdgeS003G031082F01LogP1 * (q11EdgeS003G031082F01LogY ^ 2)) = N3.frac (60190330967165310818343120442930149790980961) (19856628294182309401984447673154326395220060150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19856628294182309401984447673154326395220060150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19856628294182309401984447673154326395220060150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60190330967165310818343120442930149790980961 : Int) * 19856628294182309401984447673154326395220060150625 = (60190330967165310818343120442930149790980961 : Int) * 19856628294182309401984447673154326395220060150625 := rfl
  have hBridge19 : (q11EdgeS003G031082F01LogP1 * (q11EdgeS003G031082F01LogY ^ 2)) = q11EdgeS003G031082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 1 q11EdgeS003G031082F01LogP1 q11EdgeS003G031082F01LogP2 q11EdgeS003G031082F01LogP1_exact hBridge19
theorem q11EdgeS003G031082F01LogP3_exact : (q11EdgeS003G031082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082F01LogP3 := by
  have hBridge1 : q11EdgeS003G031082F01LogP3 = N3.frac (466971200394802451620725152180845972018490716896042727744069400209) (88482678150647964637649645616714355662147868006226495094956394807645140625) := rfl
  have hBridge2 : q11EdgeS003G031082F01LogP2 = N3.frac (60190330967165310818343120442930149790980961) (19856628294182309401984447673154326395220060150625) := rfl
  have hBridge3 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt4 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge8 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge10 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge9.trans hBridge8
  have hInt11 : (19856628294182309401984447673154326395220060150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88482678150647964637649645616714355662147868006226495094956394807645140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60190330967165310818343120442930149790980961 : Int) * (7758242775729908209969 : Int) * (88482678150647964637649645616714355662147868006226495094956394807645140625 : Int) = (466971200394802451620725152180845972018490716896042727744069400209 : Int) * 19856628294182309401984447673154326395220060150625 * 4456077680447492984658225 := rfl
  have hBridge15 : (q11EdgeS003G031082F01LogP2 * (q11EdgeS003G031082F01LogY ^ 2)) = N3.frac (466971200394802451620725152180845972018490716896042727744069400209) (88482678150647964637649645616714355662147868006226495094956394807645140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88482678150647964637649645616714355662147868006226495094956394807645140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88482678150647964637649645616714355662147868006226495094956394807645140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (466971200394802451620725152180845972018490716896042727744069400209 : Int) * 88482678150647964637649645616714355662147868006226495094956394807645140625 = (466971200394802451620725152180845972018490716896042727744069400209 : Int) * 88482678150647964637649645616714355662147868006226495094956394807645140625 := rfl
  have hBridge19 : (q11EdgeS003G031082F01LogP2 * (q11EdgeS003G031082F01LogY ^ 2)) = q11EdgeS003G031082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 2 q11EdgeS003G031082F01LogP2 q11EdgeS003G031082F01LogP3 q11EdgeS003G031082F01LogP2_exact hBridge19
theorem q11EdgeS003G031082F01LogP4_exact : (q11EdgeS003G031082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082F01LogP4 := by
  have hBridge1 : q11EdgeS003G031082F01LogP4 = N3.frac (3622875941936899380826023395721679974530364170767414339550352564537471449437258664483521) (394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625) := rfl
  have hBridge2 : q11EdgeS003G031082F01LogP3 = N3.frac (466971200394802451620725152180845972018490716896042727744069400209) (88482678150647964637649645616714355662147868006226495094956394807645140625) := rfl
  have hBridge3 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt4 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge8 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge10 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge9.trans hBridge8
  have hInt11 : (88482678150647964637649645616714355662147868006226495094956394807645140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (466971200394802451620725152180845972018490716896042727744069400209 : Int) * (7758242775729908209969 : Int) * (394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625 : Int) = (3622875941936899380826023395721679974530364170767414339550352564537471449437258664483521 : Int) * 88482678150647964637649645616714355662147868006226495094956394807645140625 * 4456077680447492984658225 := rfl
  have hBridge15 : (q11EdgeS003G031082F01LogP3 * (q11EdgeS003G031082F01LogY ^ 2)) = N3.frac (3622875941936899380826023395721679974530364170767414339550352564537471449437258664483521) (394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3622875941936899380826023395721679974530364170767414339550352564537471449437258664483521 : Int) * 394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625 = (3622875941936899380826023395721679974530364170767414339550352564537471449437258664483521 : Int) * 394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625 := rfl
  have hBridge19 : (q11EdgeS003G031082F01LogP3 * (q11EdgeS003G031082F01LogY ^ 2)) = q11EdgeS003G031082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 3 q11EdgeS003G031082F01LogP3 q11EdgeS003G031082F01LogP4 q11EdgeS003G031082F01LogP3_exact hBridge19
theorem q11EdgeS003G031082F01LogP5_exact : (q11EdgeS003G031082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082F01LogP5 := by
  have hBridge1 : q11EdgeS003G031082F01LogP5 = N3.frac (28107151103897636020914386547647476750646108209110090128570455970141299290089784183619619268978377369008420849) (1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625) := rfl
  have hBridge2 : q11EdgeS003G031082F01LogP4 = N3.frac (3622875941936899380826023395721679974530364170767414339550352564537471449437258664483521) (394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625) := rfl
  have hBridge3 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt4 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge8 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge10 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge9.trans hBridge8
  have hInt11 : (394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3622875941936899380826023395721679974530364170767414339550352564537471449437258664483521 : Int) * (7758242775729908209969 : Int) * (1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625 : Int) = (28107151103897636020914386547647476750646108209110090128570455970141299290089784183619619268978377369008420849 : Int) * 394285687213321450495446443547489250388861700759085637876326376763917239695756652963643097687890625 * 4456077680447492984658225 := rfl
  have hBridge15 : (q11EdgeS003G031082F01LogP4 * (q11EdgeS003G031082F01LogY ^ 2)) = N3.frac (28107151103897636020914386547647476750646108209110090128570455970141299290089784183619619268978377369008420849) (1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28107151103897636020914386547647476750646108209110090128570455970141299290089784183619619268978377369008420849 : Int) * 1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625 = (28107151103897636020914386547647476750646108209110090128570455970141299290089784183619619268978377369008420849 : Int) * 1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625 := rfl
  have hBridge19 : (q11EdgeS003G031082F01LogP4 * (q11EdgeS003G031082F01LogY ^ 2)) = q11EdgeS003G031082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 4 q11EdgeS003G031082F01LogP4 q11EdgeS003G031082F01LogP5 q11EdgeS003G031082F01LogP4_exact hBridge19
theorem q11EdgeS003G031082F01LogP6_exact : (q11EdgeS003G031082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082F01LogP6 := by
  have hBridge1 : q11EdgeS003G031082F01LogP6 = N3.frac (218062101998162749348412914173879545479273749078300191326688383333005469528515662320705509376561602166142397722692732213381009243681) (7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625) := rfl
  have hBridge2 : q11EdgeS003G031082F01LogP5 = N3.frac (28107151103897636020914386547647476750646108209110090128570455970141299290089784183619619268978377369008420849) (1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625) := rfl
  have hBridge3 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hInt4 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge8 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge10 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge9.trans hBridge8
  have hInt11 : (1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28107151103897636020914386547647476750646108209110090128570455970141299290089784183619619268978377369008420849 : Int) * (7758242775729908209969 : Int) * (7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625 : Int) = (218062101998162749348412914173879545479273749078300191326688383333005469528515662320705509376561602166142397722692732213381009243681 : Int) * 1756967650511183193197092395626750987885356691027881562822467358079932098462609730448722680964361536536101654422486806640625 * 4456077680447492984658225 := rfl
  have hBridge15 : (q11EdgeS003G031082F01LogP5 * (q11EdgeS003G031082F01LogY ^ 2)) = N3.frac (218062101998162749348412914173879545479273749078300191326688383333005469528515662320705509376561602166142397722692732213381009243681) (7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218062101998162749348412914173879545479273749078300191326688383333005469528515662320705509376561602166142397722692732213381009243681 : Int) * 7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625 = (218062101998162749348412914173879545479273749078300191326688383333005469528515662320705509376561602166142397722692732213381009243681 : Int) * 7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625 := rfl
  have hBridge19 : (q11EdgeS003G031082F01LogP5 * (q11EdgeS003G031082F01LogY ^ 2)) = q11EdgeS003G031082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01LogY ^ 2) 5 q11EdgeS003G031082F01LogP5 q11EdgeS003G031082F01LogP6 q11EdgeS003G031082F01LogP5_exact hBridge19
def q11EdgeS003G031082F01LogPositive : QI := ⟨((2956684094291 : Rat) / 1099511627776), ((2956684094293 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082F01LogPositive_exact : logPos q11EdgeS003G031082F01LogArgument q11EdgeS003G031082F01LogK = q11EdgeS003G031082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082F01LogArgument q11EdgeS003G031082F01LogK q11EdgeS003G031082F01LogDown q11EdgeS003G031082F01LogUp q11EdgeS003G031082F01LogY q11EdgeS003G031082F01LogH0 q11EdgeS003G031082F01LogP6 q11EdgeS003G031082F01LogPositive
    q11EdgeS003G031082F01LogDown_exact q11EdgeS003G031082F01LogUp_exact q11EdgeS003G031082F01LogY_exact q11EdgeS003G031082F01LogH0_exact q11EdgeS003G031082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F01LogDown = N3.frac (1011430740089) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G031082F01LogUp = N3.frac (505715370045) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G031082F01LogY = N3.frac (-88080887687) (2110942367865) := rfl
  have hBridge7 : q11EdgeS003G031082F01LogH0 = N3.frac (135365104620342054299596682180309373401204290570060190515004188704313448880310081295844942833891188723032348940757698928667868) (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125) := rfl
  have hBridge8 : q11EdgeS003G031082F01LogP6 = N3.frac (218062101998162749348412914173879545479273749078300191326688383333005469528515662320705509376561602166142397722692732213381009243681) (7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1011430740089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1011430740088 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2110942367865 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2110942367864 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-88080887687 : Int) * 1 < (0 : Int) * 2110942367865 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88080887686 rfl
  have hBridge16 : q11EdgeS003G031082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G031082F01LogY) = N3.frac (88080887687) (2110942367865) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88080887687) (2110942367865))
  have hInt18 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-88080887687 : Int) * (135365104620342054299596682180309373401204290570060190515004188704313448880310081295844942833891188723032348940757698928667868 : Int) * (285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125 : Int) = (-11923078576803353260285630812521664201464820308243984845581906633599186943270208176353157829518905291092333277118672296016554705833741316 : Int) * 2110942367865 * 135286509089361105876176114463259826067172465209146880337329986572154771581620949244551646434255838313279827390531484111328125 := rfl
  have hBridge22 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogH0) = N3.frac (-11923078576803353260285630812521664201464820308243984845581906633599186943270208176353157829518905291092333277118672296016554705833741316) (285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11923078576803353260285630812521664201464820308243984845581906633599186943270208176353157829518905291092333277118672296016554705833741316 : Int) * (285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125 : Int) = (-23846157153606706520571261625043328402929640616487969691163813267198373886540416352706315659037810582184666554237344592033109411667482632 : Int) * 1 * 285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogH0)) = N3.frac (-23846157153606706520571261625043328402929640616487969691163813267198373886540416352706315659037810582184666554237344592033109411667482632) (285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16526956913744844910176591382675972987353336241940867863196584258222692821481226241187570197041126514549869206410539412431276859843121692194232288765299072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88080887687 : Int) * (218062101998162749348412914173879545479273749078300191326688383333005469528515662320705509376561602166142397722692732213381009243681 : Int) * (16526956913744844910176591382675972987353336241940867863196584258222692821481226241187570197041126514549869206410539412431276859843121692194232288765299072265625 : Int) = (19207103514891311405704690325049854634426519678893178921116651018002057481697888896690479745999047870632764447861383117297979593731374975455847 : Int) * 2110942367865 * 7829184332711154715471889789302233621618767841633183574349986252566389801873401436433947869371538179726859724800248774617095773036485675176025390625 := rfl
  have hBridge32 : ((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) = N3.frac (19207103514891311405704690325049854634426519678893178921116651018002057481697888896690479745999047870632764447861383117297979593731374975455847) (16526956913744844910176591382675972987353336241940867863196584258222692821481226241187570197041126514549869206410539412431276859843121692194232288765299072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2110942367865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-88080887687 : Int) * (-88080887687 : Int) * (4456077680447492984658225 : Int) = (7758242775729908209969 : Int) * 2110942367865 * 2110942367865 := rfl
  have hBridge37 : (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) = N3.frac (7758242775729908209969) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G031082F01LogY ^ 2) = (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogY) := pow_two q11EdgeS003G031082F01LogY
  have hBridge39 : (q11EdgeS003G031082F01LogY ^ 2) = N3.frac (7758242775729908209969) (4456077680447492984658225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4456077680447492984658225 - (7758242775729908209969 : Int) * 1) * (4456077680447492984658225 : Int) = (4448319437671763076448256 : Int) * 1 * 4456077680447492984658225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2)) = N3.frac (4448319437671763076448256) (4456077680447492984658225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16526956913744844910176591382675972987353336241940867863196584258222692821481226241187570197041126514549869206410539412431276859843121692194232288765299072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4456077680447492984658225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (16498182697208300120249168288297708301061058051251059438590415449646569780809788497529496769135330107289156195420688055369223648253411826432270034534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4448319437671763076448256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19207103514891311405704690325049854634426519678893178921116651018002057481697888896690479745999047870632764447861383117297979593731374975455847 : Int) * 4456077680447492984658225 * (16498182697208300120249168288297708301061058051251059438590415449646569780809788497529496769135330107289156195420688055369223648253411826432270034534400000000000 : Int) = (19207103514891311405704690325049854634426519678893178921116651018002057481697888896690479745999047870632764447861383117297979593731374975455847 : Int) * 16526956913744844910176591382675972987353336241940867863196584258222692821481226241187570197041126514549869206410539412431276859843121692194232288765299072265625 * (4448319437671763076448256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) / ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2))) = N3.frac (19207103514891311405704690325049854634426519678893178921116651018002057481697888896690479745999047870632764447861383117297979593731374975455847) (16498182697208300120249168288297708301061058051251059438590415449646569780809788497529496769135330107289156195420688055369223648253411826432270034534400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16498182697208300120249168288297708301061058051251059438590415449646569780809788497529496769135330107289156195420688055369223648253411826432270034534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8249091348604150060124584144148854150530529025625529719295207724823284890404894248764748384567665053644578097710344027684611824126705913216135017267200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19207103514891311405704690325049854634426519678893178921116651018002057481697888896690479745999047870632764447861383117297979593731374975455847 : Int) * (8249091348604150060124584144148854150530529025625529719295207724823284890404894248764748384567665053644578097710344027684611824126705913216135017267200000000000 : Int) = (19207103514891311405704690325049854634426519678893178921116651018002057481697888896690479745999047870632764447861383117297979593731374975455847 : Int) * 1 * 16498182697208300120249168288297708301061058051251059438590415449646569780809788497529496769135330107289156195420688055369223648253411826432270034534400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) / ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2)))) = N3.frac (19207103514891311405704690325049854634426519678893178921116651018002057481697888896690479745999047870632764447861383117297979593731374975455847) (8249091348604150060124584144148854150530529025625529719295207724823284890404894248764748384567665053644578097710344027684611824126705913216135017267200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G031082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G031082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G031082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G031082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((505715370045 : Int) * 1099511627776 - (1011430740089 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G031082F01LogUp - q11EdgeS003G031082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1011430740089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1011430740089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1011430740089 : Int) = (1 : Int) * 1099511627776 * (1011430740089 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G031082F01LogUp - q11EdgeS003G031082F01LogDown) / q11EdgeS003G031082F01LogDown) = N3.frac (1) (1011430740089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8249091348604150060124584144148854150530529025625529719295207724823284890404894248764748384567665053644578097710344027684611824126705913216135017267200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1649818269720830012024916828829770830106105805125105943859041544964656978080978849752949676913533010728915619542068805536922364825341182643227003453440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23846157153606706520571261625043328402929640616487969691163813267198373886540416352706315659037810582184666554237344592033109411667482632 : Int) * 8249091348604150060124584144148854150530529025625529719295207724823284890404894248764748384567665053644578097710344027684611824126705913216135017267200000000000 - (19207103514891311405704690325049854634426519678893178921116651018002057481697888896690479745999047870632764447861383117297979593731374975455847 : Int) * 285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125) * (1649818269720830012024916828829770830106105805125105943859041544964656978080978849752949676913533010728915619542068805536922364825341182643227003453440000000000 : Int) = (-137760161532680880672572926507908748058407083802144567486032509192184362997922518628902263704584420812118374168159145405571441873082388891359827965087092658299 : Int) * 285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125 * 8249091348604150060124584144148854150530529025625529719295207724823284890404894248764748384567665053644578097710344027684611824126705913216135017267200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) / ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2))))) = N3.frac (-137760161532680880672572926507908748058407083802144567486032509192184362997922518628902263704584420812118374168159145405571441873082388891359827965087092658299) (1649818269720830012024916828829770830106105805125105943859041544964656978080978849752949676913533010728915619542068805536922364825341182643227003453440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G031082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1649818269720830012024916828829770830106105805125105943859041544964656978080978849752949676913533010728915619542068805536922364825341182643227003453440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (80557532701212402930904142032703653813774697515874313664992262937727391507860295398093245943043604039497832985452578395357537344987362433751318528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-137760161532680880672572926507908748058407083802144567486032509192184362997922518628902263704584420812118374168159145405571441873082388891359827965087092658299 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1649818269720830012024916828829770830106105805125105943859041544964656978080978849752949676913533010728915619542068805536922364825341182643227003453440000000000) * (80557532701212402930904142032703653813774697515874313664992262937727391507860295398093245943043604039497832985452578395357537344987362433751318528000000000000000000000 : Int) = (216626336271505955360731187754740829756343949636430653185027771333223816836516453439354900042095423021173132001707877903488521826957311026213049263688452832564734053329 : Int) * 1649818269720830012024916828829770830106105805125105943859041544964656978080978849752949676913533010728915619542068805536922364825341182643227003453440000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) / ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2))))) + ((q11EdgeS003G031082F01LogK : Rat) * L2.lo)) = N3.frac (216626336271505955360731187754740829756343949636430653185027771333223816836516453439354900042095423021173132001707877903488521826957311026213049263688452832564734053329) (80557532701212402930904142032703653813774697515874313664992262937727391507860295398093245943043604039497832985452578395357537344987362433751318528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8249091348604150060124584144148854150530529025625529719295207724823284890404894248764748384567665053644578097710344027684611824126705913216135017267200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (249972465109216668488623761943904671228197849261379688463491143176463178497118007538325708623262577383169033263949819020745812852324421612610152038400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23846157153606706520571261625043328402929640616487969691163813267198373886540416352706315659037810582184666554237344592033109411667482632 : Int) * 8249091348604150060124584144148854150530529025625529719295207724823284890404894248764748384567665053644578097710344027684611824126705913216135017267200000000000 + (19207103514891311405704690325049854634426519678893178921116651018002057481697888896690479745999047870632764447861383117297979593731374975455847 : Int) * 285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125) * (249972465109216668488623761943904671228197849261379688463491143176463178497118007538325708623262577383169033263949819020745812852324421612610152038400000000000 : Int) = (-20872751747375889846929018265361240269171356633667077835670399641653453719888198701224131973549827596352496328566666235222070110383203329116362192808651890297 : Int) * 285582023837285777718290172556828970784965094253925848035861171806493048197765137713182835474212303378235506506107015150799617457470703125 * 8249091348604150060124584144148854150530529025625529719295207724823284890404894248764748384567665053644578097710344027684611824126705913216135017267200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) / ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2))))) = N3.frac (-20872751747375889846929018265361240269171356633667077835670399641653453719888198701224131973549827596352496328566666235222070110383203329116362192808651890297) (249972465109216668488623761943904671228197849261379688463491143176463178497118007538325708623262577383169033263949819020745812852324421612610152038400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (249972465109216668488623761943904671228197849261379688463491143176463178497118007538325708623262577383169033263949819020745812852324421612610152038400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1011430740089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2749697116201383353374861381382951383510176341875176573098402574941094963468298082921582794855888351214859365903448009228203941375568637738711672422400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20872751747375889846929018265361240269171356633667077835670399641653453719888198701224131973549827596352496328566666235222070110383203329116362192808651890297 : Int) * 1011430740089 + (1 : Int) * 249972465109216668488623761943904671228197849261379688463491143176463178497118007538325708623262577383169033263949819020745812852324421612610152038400000000000) * (2749697116201383353374861381382951383510176341875176573098402574941094963468298082921582794855888351214859365903448009228203941375568637738711672422400000000000 : Int) = (-229600269218416167053077222397582029637980481883475417064664653430895255598987398095197462360715926368135863366970903777319744697216895654923605599295170793267 : Int) * 249972465109216668488623761943904671228197849261379688463491143176463178497118007538325708623262577383169033263949819020745812852324421612610152038400000000000 * 1011430740089 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) / ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2))))) + ((q11EdgeS003G031082F01LogUp - q11EdgeS003G031082F01LogDown) / q11EdgeS003G031082F01LogDown)) = N3.frac (-229600269218416167053077222397582029637980481883475417064664653430895255598987398095197462360715926368135863366970903777319744697216895654923605599295170793267) (2749697116201383353374861381382951383510176341875176573098402574941094963468298082921582794855888351214859365903448009228203941375568637738711672422400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G031082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2749697116201383353374861381382951383510176341875176573098402574941094963468298082921582794855888351214859365903448009228203941375568637738711672422400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (26852510900404134310301380677567884604591565838624771221664087645909130502620098466031081981014534679832610995150859465119179114995787477917106176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-229600269218416167053077222397582029637980481883475417064664653430895255598987398095197462360715926368135863366970903777319744697216895654923605599295170793267 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2749697116201383353374861381382951383510176341875176573098402574941094963468298082921582794855888351214859365903448009228203941375568637738711672422400000000000) * (26852510900404134310301380677567884604591565838624771221664087645909130502620098466031081981014534679832610995150859465119179114995787477917106176000000000000000000000 : Int) = (72208778757195200947836923687586833394102255054386038050081817989234560583102591347487479932659391989971914034026824131600588941227315373330022835044773257223917015397 : Int) * 2749697116201383353374861381382951383510176341875176573098402574941094963468298082921582794855888351214859365903448009228203941375568637738711672422400000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) / ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2))))) + ((q11EdgeS003G031082F01LogUp - q11EdgeS003G031082F01LogDown) / q11EdgeS003G031082F01LogDown)) + ((q11EdgeS003G031082F01LogK : Rat) * L2.hi)) = N3.frac (72208778757195200947836923687586833394102255054386038050081817989234560583102591347487479932659391989971914034026824131600588941227315373330022835044773257223917015397) (26852510900404134310301380677567884604591565838624771221664087645909130502620098466031081981014534679832610995150859465119179114995787477917106176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (80557532701212402930904142032703653813774697515874313664992262937727391507860295398093245943043604039497832985452578395357537344987362433751318528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2956684094291 : Int) * 80557532701212402930904142032703653813774697515874313664992262937727391507860295398093245943043604039497832985452578395357537344987362433751318528000000000000000000000 ≤ (216626336271505955360731187754740829756343949636430653185027771333223816836516453439354900042095423021173132001707877903488521826957311026213049263688452832564734053329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32855388179474478080142008019784022625498180443910032801389065369998292040575675173920906486294769263904714098952438905769937418448089403841700020248719868307181666304 rfl
  have hInt115 : (216626336271505955360731187754740829756343949636430653185027771333223816836516453439354900042095423021173132001707877903488521826957311026213049263688452832564734053329 : Int) * 1099511627776 < ((2956684094291 : Int)+1) * 80557532701212402930904142032703653813774697515874313664992262937727391507860295398093245943043604039497832985452578395357537344987362433751318528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47702144521737924850762134012919631188276517071964280863603197567729099467284620224172339456748834775593118886500139489587599926539273029909618507751280131692818333695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) / ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2))))) + ((q11EdgeS003G031082F01LogK : Rat) * L2.lo))) = N3.frac (2956684094291) 1099511627776 := root129_rdn_cert (2956684094291 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (26852510900404134310301380677567884604591565838624771221664087645909130502620098466031081981014534679832610995150859465119179114995787477917106176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2956684094293 : Int)-1) * 26852510900404134310301380677567884604591565838624771221664087645909130502620098466031081981014534679832610995150859465119179114995787477917106176000000000000000000000 < (72208778757195200947836923687586833394102255054386038050081817989234560583102591347487479932659391989971914034026824131600588941227315373330022835044773257223917015397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13290396305834215722981497021500986883946974371343356917307031930681366886724153581702342339767429711992331452565519589267906823948520371169434499102548517899124867071 rfl
  have hInt119 : (72208778757195200947836923687586833394102255054386038050081817989234560583102591347487479932659391989971914034026824131600588941227315373330022835044773257223917015397 : Int) * 1099511627776 ≤ (2956684094293 : Int) * 26852510900404134310301380677567884604591565838624771221664087645909130502620098466031081981014534679832610995150859465119179114995787477917106176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13562114594569918587319883656066897720644591467281414304357055715227763615895944884328739641247104967840279542585339875851272291047267106747671676897451482100875132928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) / ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2))))) + ((q11EdgeS003G031082F01LogUp - q11EdgeS003G031082F01LogDown) / q11EdgeS003G031082F01LogDown)) + ((q11EdgeS003G031082F01LogK : Rat) * L2.hi))) = N3.frac (2956684094293) 1099511627776 := root129_rup_cert (2956684094293 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G031082F01LogPositive.lo = N3.frac (2956684094291) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G031082F01LogPositive.hi = N3.frac (2956684094293) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2956684094291 : Int) * 1099511627776 = (2956684094291 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) / ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2))))) + ((q11EdgeS003G031082F01LogK : Rat) * L2.lo))) = q11EdgeS003G031082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2956684094293 : Int) * 1099511627776 = (2956684094293 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G031082F01LogY * q11EdgeS003G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F01LogY) * q11EdgeS003G031082F01LogP6) / ((1 : Rat) - (q11EdgeS003G031082F01LogY ^ 2))))) + ((q11EdgeS003G031082F01LogUp - q11EdgeS003G031082F01LogDown) / q11EdgeS003G031082F01LogDown)) + ((q11EdgeS003G031082F01LogK : Rat) * L2.hi))) = q11EdgeS003G031082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G031082F01LogValue : QI := ⟨((2956684094291 : Rat) / 1099511627776), ((2956684094293 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082F01LogValue_exact : logI q11EdgeS003G031082F01LogArgument = q11EdgeS003G031082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082F01LogArgument q11EdgeS003G031082F01LogK q11EdgeS003G031082F01LogPositive q11EdgeS003G031082F01LogValue q11EdgeS003G031082F01LogK_exact q11EdgeS003G031082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F01LogArgument = N3.frac (24792992377774477057359843285563844293338841) (1684506309122428803295376766640746025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt7 : (0 : Int) * 1684506309122428803295376766640746025000000 < (24792992377774477057359843285563844293338841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24792992377774477057359843285563844293338840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082F01LogPositive.lo = N3.frac (2956684094291) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G031082F01LogPositive.hi = N3.frac (2956684094293) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G031082F01LogValue.lo = N3.frac (2956684094291) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G031082F01LogValue.hi = N3.frac (2956684094293) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2956684094291 : Int) * 1099511627776 = (2956684094291 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G031082F01LogPositive.lo = q11EdgeS003G031082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2956684094293 : Int) * 1099511627776 = (2956684094293 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G031082F01LogPositive.hi = q11EdgeS003G031082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082F01AtanMagnitude : Rat := ((4947635607666480245221 : Rat) / 560262680825000000000)
def q11EdgeS003G031082F01AtanReduced : Rat := ((560262680825000000000 : Rat) / 4947635607666480245221)
def q11EdgeS003G031082F01AtanRatio : Rat := ((560262680825000000000 : Rat) / 4947635607666480245221)
def q11EdgeS003G031082F01AtanDown : Rat := ((124507013253 : Rat) / 1099511627776)
def q11EdgeS003G031082F01AtanUp : Rat := ((62253506627 : Rat) / 549755813888)
def q11EdgeS003G031082F01AtanIndex : Nat := 0
theorem q11EdgeS003G031082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082F01AtanArgument = q11EdgeS003G031082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082F01AtanArgument = N3.frac (4947635607666480245221) (560262680825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (0 : Int) * 560262680825000000000 ≤ (4947635607666480245221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4947635607666480245221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082F01AtanMagnitude = N3.frac (4947635607666480245221) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4947635607666480245221 : Int) * 560262680825000000000 = (4947635607666480245221 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082F01AtanArgument = q11EdgeS003G031082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082F01AtanMagnitude = q11EdgeS003G031082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G031082F01AtanMagnitude = N3.frac (4947635607666480245221) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (1 : Int) * 560262680825000000000 < (4947635607666480245221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4387372926841480245220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4947635607666480245221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4947635607666480245221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 560262680825000000000 * (4947635607666480245221 : Int) = (560262680825000000000 : Int) * 1 * (4947635607666480245221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082F01AtanMagnitude) = N3.frac (560262680825000000000) (4947635607666480245221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082F01AtanReduced = N3.frac (560262680825000000000) (4947635607666480245221) := rfl
  have hInt14 : (4947635607666480245221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4947635607666480245221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (560262680825000000000 : Int) * 4947635607666480245221 = (560262680825000000000 : Int) * 4947635607666480245221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082F01AtanMagnitude) = q11EdgeS003G031082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082F01AtanIndex_exact : atIdx q11EdgeS003G031082F01AtanReduced = q11EdgeS003G031082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G031082F01AtanReduced = N3.frac (560262680825000000000) (4947635607666480245221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4947635607666480245221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4947635607666480245220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (560262680825000000000 : Int) * 8 < (1 : Int) * 4947635607666480245221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 465534161066480245220 rfl
  have hBridge13 : q11EdgeS003G031082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G031082F01AtanIndex]
theorem q11EdgeS003G031082F01AtanRatio_exact : (q11EdgeS003G031082F01AtanReduced - (q11EdgeS003G031082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082F01AtanReduced * ((q11EdgeS003G031082F01AtanIndex : Rat) / 4)) = q11EdgeS003G031082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G031082F01AtanReduced = N3.frac (560262680825000000000) (4947635607666480245221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G031082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G031082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G031082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4947635607666480245221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4947635607666480245221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((560262680825000000000 : Int) * 1 - (0 : Int) * 4947635607666480245221) * (4947635607666480245221 : Int) = (560262680825000000000 : Int) * 4947635607666480245221 * 1 := rfl
  have hBridge16 : (q11EdgeS003G031082F01AtanReduced - ((q11EdgeS003G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (560262680825000000000) (4947635607666480245221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4947635607666480245221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560262680825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4947635607666480245221 * 1 := rfl
  have hBridge22 : (q11EdgeS003G031082F01AtanReduced * ((q11EdgeS003G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082F01AtanReduced * ((q11EdgeS003G031082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4947635607666480245221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4947635607666480245221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (560262680825000000000 : Int) * 1 * (4947635607666480245221 : Int) = (560262680825000000000 : Int) * 4947635607666480245221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082F01AtanReduced - ((q11EdgeS003G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082F01AtanReduced * ((q11EdgeS003G031082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (560262680825000000000) (4947635607666480245221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082F01AtanRatio = N3.frac (560262680825000000000) (4947635607666480245221) := rfl
  have hInt35 : (4947635607666480245221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4947635607666480245221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (560262680825000000000 : Int) * 4947635607666480245221 = (560262680825000000000 : Int) * 4947635607666480245221 := rfl
  have hBridge38 : ((q11EdgeS003G031082F01AtanReduced - ((q11EdgeS003G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082F01AtanReduced * ((q11EdgeS003G031082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082F01AtanDown_exact : rdn q11EdgeS003G031082F01AtanRatio = q11EdgeS003G031082F01AtanDown := by
  have hBridge1 : q11EdgeS003G031082F01AtanRatio = N3.frac (560262680825000000000) (4947635607666480245221) := rfl
  have hInt2 : 0 < (4947635607666480245221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124507013253 : Int) * 4947635607666480245221 ≤ (560262680825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1296128299606263086087 rfl
  have hInt4 : (560262680825000000000 : Int) * 1099511627776 < ((124507013253 : Int)+1) * 4947635607666480245221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3651507308060217159133 rfl
  have hBridge5 : (rdn q11EdgeS003G031082F01AtanRatio) = N3.frac (124507013253) 1099511627776 := root129_rdn_cert (124507013253 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124507013253 : Int) * 1099511627776 = (124507013253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082F01AtanRatio) = q11EdgeS003G031082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082F01AtanUp_exact : rup q11EdgeS003G031082F01AtanRatio = q11EdgeS003G031082F01AtanUp := by
  have hBridge1 : q11EdgeS003G031082F01AtanRatio = N3.frac (560262680825000000000) (4947635607666480245221) := rfl
  have hInt2 : 0 < (4947635607666480245221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124507013254 : Int)-1) * 4947635607666480245221 < (560262680825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1296128299606263086086 rfl
  have hInt4 : (560262680825000000000 : Int) * 1099511627776 ≤ (124507013254 : Int) * 4947635607666480245221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3651507308060217159134 rfl
  have hBridge5 : (rup q11EdgeS003G031082F01AtanRatio) = N3.frac (124507013254) 1099511627776 := root129_rup_cert (124507013254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082F01AtanUp = N3.frac (62253506627) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124507013254 : Int) * 549755813888 = (62253506627 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082F01AtanRatio) = q11EdgeS003G031082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082F01AtanH0 : Rat := ((141421316983672554452151446067800914780755637260602747661666232000329512153027893918459753446397057265025357609482403009571 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G031082F01AtanH1 : Rat := ((116583625270788795982188099287423805822007446794915171826743951932210550523453732965762145741894703 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G031082F01AtanH2 : Rat := ((19259061536042717990806967707847394988986870473081323732700515308507984851 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G031082F01AtanH3 : Rat := ((15917862549382091467952277440030969887054611113751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G031082F01AtanH4 : Rat := ((13158666048618276462989855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G031082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082F01AtanP1 : Rat := ((15501996349182717642009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G031082F01AtanP2 : Rat := ((240311890810074306239676199786983329081556081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G031082F01AtanP3 : Rat := ((3725314054002967769781709422138200335970903472881923071772815006729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G031082F01AtanP4 : Rat := ((57749804864713075802011142747347820891921828955158447032919377251121031257798692348078561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G031082F01AtanP5 : Rat := ((895237264178796448186697232187596901442417011928205154443867240597065233726239757640181450245018335127805869049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G031082F01AtanP6 : Rat := ((13877964800952026664953686052528790111310985835214278961625000361395992923291937625228748686542000983448976735871893724143544315279441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G031082F01AtanH6_exact : hsum (-q11EdgeS003G031082F01AtanDown ^ 2) 6 0 = q11EdgeS003G031082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge8 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (-15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082F01AtanH5_exact : hsum (-q11EdgeS003G031082F01AtanDown ^ 2) 5 1 = q11EdgeS003G031082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge8 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (-15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15501996349182717642009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH6)) = q11EdgeS003G031082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F01AtanDown ^ 2) 5 0 q11EdgeS003G031082F01AtanH6 q11EdgeS003G031082F01AtanH5 q11EdgeS003G031082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aa3dfed56e0847a1 : q11EdgeS003G031082F01AtanH4 = N3.frac (13158666048618276462989855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanH4_exact : hsum (-q11EdgeS003G031082F01AtanDown ^ 2) 4 2 = q11EdgeS003G031082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge8 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (-15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F01AtanH4 = N3.frac (13158666048618276462989855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa3dfed56e0847a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15501996349182717642009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15501996349182717642009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH5) = N3.frac (-15501996349182717642009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15501996349182717642009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13158666048618276462989855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH5)) = N3.frac (13158666048618276462989855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13158666048618276462989855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13158666048618276462989855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH5)) = q11EdgeS003G031082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F01AtanDown ^ 2) 4 1 q11EdgeS003G031082F01AtanH5 q11EdgeS003G031082F01AtanH4 q11EdgeS003G031082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_620481061d1329f6 : q11EdgeS003G031082F01AtanH3 = N3.frac (15917862549382091467952277440030969887054611113751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanH3_exact : hsum (-q11EdgeS003G031082F01AtanDown ^ 2) 3 3 = q11EdgeS003G031082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge8 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (-15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F01AtanH3 = N3.frac (15917862549382091467952277440030969887054611113751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_620481061d1329f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F01AtanH4 = N3.frac (13158666048618276462989855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa3dfed56e0847a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15501996349182717642009 : Int) * (13158666048618276462989855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-22665065893977233184036531406877618451520979855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH4) = N3.frac (-22665065893977233184036531406877618451520979855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-22665065893977233184036531406877618451520979855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15917862549382091467952277440030969887054611113751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH4)) = N3.frac (15917862549382091467952277440030969887054611113751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15917862549382091467952277440030969887054611113751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15917862549382091467952277440030969887054611113751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH4)) = q11EdgeS003G031082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F01AtanDown ^ 2) 3 2 q11EdgeS003G031082F01AtanH4 q11EdgeS003G031082F01AtanH3 q11EdgeS003G031082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c555e08e90720c5a : q11EdgeS003G031082F01AtanH2 = N3.frac (19259061536042717990806967707847394988986870473081323732700515308507984851) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanH2_exact : hsum (-q11EdgeS003G031082F01AtanDown ^ 2) 2 4 = q11EdgeS003G031082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge8 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (-15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F01AtanH2 = N3.frac (19259061536042717990806967707847394988986870473081323732700515308507984851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c555e08e90720c5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F01AtanH3 = N3.frac (15917862549382091467952277440030969887054611113751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_620481061d1329f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15501996349182717642009 : Int) * (15917862549382091467952277440030969887054611113751 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-35251235303901926921860960064941737023090478510096961327430581142166537 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH3) = N3.frac (-35251235303901926921860960064941737023090478510096961327430581142166537) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-35251235303901926921860960064941737023090478510096961327430581142166537 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19259061536042717990806967707847394988986870473081323732700515308507984851 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH3)) = N3.frac (19259061536042717990806967707847394988986870473081323732700515308507984851) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19259061536042717990806967707847394988986870473081323732700515308507984851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19259061536042717990806967707847394988986870473081323732700515308507984851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH3)) = q11EdgeS003G031082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F01AtanDown ^ 2) 2 3 q11EdgeS003G031082F01AtanH3 q11EdgeS003G031082F01AtanH2 q11EdgeS003G031082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_be767c96ea3998b6 : q11EdgeS003G031082F01AtanH1 = N3.frac (116583625270788795982188099287423805822007446794915171826743951932210550523453732965762145741894703) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanH1_exact : hsum (-q11EdgeS003G031082F01AtanDown ^ 2) 1 5 = q11EdgeS003G031082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge8 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (-15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F01AtanH1 = N3.frac (116583625270788795982188099287423805822007446794915171826743951932210550523453732965762145741894703) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be767c96ea3998b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F01AtanH2 = N3.frac (19259061536042717990806967707847394988986870473081323732700515308507984851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c555e08e90720c5a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-15501996349182717642009 : Int) * (19259061536042717990806967707847394988986870473081323732700515308507984851 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-298553901620419516512698183967186827047100644900243506781112166003844798160499095166923013205659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH2) = N3.frac (-298553901620419516512698183967186827047100644900243506781112166003844798160499095166923013205659) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-298553901620419516512698183967186827047100644900243506781112166003844798160499095166923013205659 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116583625270788795982188099287423805822007446794915171826743951932210550523453732965762145741894703 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH2)) = N3.frac (116583625270788795982188099287423805822007446794915171826743951932210550523453732965762145741894703) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116583625270788795982188099287423805822007446794915171826743951932210550523453732965762145741894703 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116583625270788795982188099287423805822007446794915171826743951932210550523453732965762145741894703 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH2)) = q11EdgeS003G031082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F01AtanDown ^ 2) 1 4 q11EdgeS003G031082F01AtanH2 q11EdgeS003G031082F01AtanH1 q11EdgeS003G031082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eeb1d696b3d5cf31 : q11EdgeS003G031082F01AtanH0 = N3.frac (141421316983672554452151446067800914780755637260602747661666232000329512153027893918459753446397057265025357609482403009571) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanH0_exact : hsum (-q11EdgeS003G031082F01AtanDown ^ 2) 0 6 = q11EdgeS003G031082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge8 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (-15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F01AtanH0 = N3.frac (141421316983672554452151446067800914780755637260602747661666232000329512153027893918459753446397057265025357609482403009571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eeb1d696b3d5cf31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F01AtanH1 = N3.frac (116583625270788795982188099287423805822007446794915171826743951932210550523453732965762145741894703) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be767c96ea3998b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-15501996349182717642009 : Int) * (116583625270788795982188099287423805822007446794915171826743951932210550523453732965762145741894703 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-602426311107417978924108392364738307378181345004545544020032609406107057898371786170740984010523463949316849018709126109 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH1) = N3.frac (-602426311107417978924108392364738307378181345004545544020032609406107057898371786170740984010523463949316849018709126109) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-602426311107417978924108392364738307378181345004545544020032609406107057898371786170740984010523463949316849018709126109 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141421316983672554452151446067800914780755637260602747661666232000329512153027893918459753446397057265025357609482403009571 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH1)) = N3.frac (141421316983672554452151446067800914780755637260602747661666232000329512153027893918459753446397057265025357609482403009571) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141421316983672554452151446067800914780755637260602747661666232000329512153027893918459753446397057265025357609482403009571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141421316983672554452151446067800914780755637260602747661666232000329512153027893918459753446397057265025357609482403009571 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082F01AtanDown ^ 2)) * q11EdgeS003G031082F01AtanH1)) = q11EdgeS003G031082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F01AtanDown ^ 2) 0 5 q11EdgeS003G031082F01AtanH1 q11EdgeS003G031082F01AtanH0 q11EdgeS003G031082F01AtanH1_exact hBridge33
theorem q11EdgeS003G031082F01AtanP0_exact : (q11EdgeS003G031082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G031082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_de86a0dc4556aab1 : q11EdgeS003G031082F01AtanP1 = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanP1_exact : (q11EdgeS003G031082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G031082F01AtanP1 = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de86a0dc4556aab1
  have hBridge2 : q11EdgeS003G031082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge10 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15501996349182717642009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F01AtanP0 * (q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15501996349182717642009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15501996349182717642009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F01AtanP0 * (q11EdgeS003G031082F01AtanDown ^ 2)) = q11EdgeS003G031082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01AtanDown ^ 2) 0 q11EdgeS003G031082F01AtanP0 q11EdgeS003G031082F01AtanP1 q11EdgeS003G031082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0a7e1a90b5853ad : q11EdgeS003G031082F01AtanP2 = N3.frac (240311890810074306239676199786983329081556081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanP2_exact : (q11EdgeS003G031082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G031082F01AtanP2 = N3.frac (240311890810074306239676199786983329081556081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0a7e1a90b5853ad
  have hBridge2 : q11EdgeS003G031082F01AtanP1 = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de86a0dc4556aab1
  have hBridge3 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge10 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15501996349182717642009 : Int) * (15501996349182717642009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (240311890810074306239676199786983329081556081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F01AtanP1 * (q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (240311890810074306239676199786983329081556081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240311890810074306239676199786983329081556081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (240311890810074306239676199786983329081556081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F01AtanP1 * (q11EdgeS003G031082F01AtanDown ^ 2)) = q11EdgeS003G031082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01AtanDown ^ 2) 1 q11EdgeS003G031082F01AtanP1 q11EdgeS003G031082F01AtanP2 q11EdgeS003G031082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_34746b95a7e1bcc2 : q11EdgeS003G031082F01AtanP3 = N3.frac (3725314054002967769781709422138200335970903472881923071772815006729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanP3_exact : (q11EdgeS003G031082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G031082F01AtanP3 = N3.frac (3725314054002967769781709422138200335970903472881923071772815006729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34746b95a7e1bcc2
  have hBridge2 : q11EdgeS003G031082F01AtanP2 = N3.frac (240311890810074306239676199786983329081556081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0a7e1a90b5853ad
  have hBridge3 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge10 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (240311890810074306239676199786983329081556081 : Int) * (15501996349182717642009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3725314054002967769781709422138200335970903472881923071772815006729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F01AtanP2 * (q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (3725314054002967769781709422138200335970903472881923071772815006729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3725314054002967769781709422138200335970903472881923071772815006729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3725314054002967769781709422138200335970903472881923071772815006729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F01AtanP2 * (q11EdgeS003G031082F01AtanDown ^ 2)) = q11EdgeS003G031082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01AtanDown ^ 2) 2 q11EdgeS003G031082F01AtanP2 q11EdgeS003G031082F01AtanP3 q11EdgeS003G031082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_950fa799b3a0367e : q11EdgeS003G031082F01AtanP4 = N3.frac (57749804864713075802011142747347820891921828955158447032919377251121031257798692348078561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanP4_exact : (q11EdgeS003G031082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G031082F01AtanP4 = N3.frac (57749804864713075802011142747347820891921828955158447032919377251121031257798692348078561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_950fa799b3a0367e
  have hBridge2 : q11EdgeS003G031082F01AtanP3 = N3.frac (3725314054002967769781709422138200335970903472881923071772815006729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34746b95a7e1bcc2
  have hBridge3 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge10 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3725314054002967769781709422138200335970903472881923071772815006729 : Int) * (15501996349182717642009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (57749804864713075802011142747347820891921828955158447032919377251121031257798692348078561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F01AtanP3 * (q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (57749804864713075802011142747347820891921828955158447032919377251121031257798692348078561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57749804864713075802011142747347820891921828955158447032919377251121031257798692348078561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (57749804864713075802011142747347820891921828955158447032919377251121031257798692348078561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F01AtanP3 * (q11EdgeS003G031082F01AtanDown ^ 2)) = q11EdgeS003G031082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01AtanDown ^ 2) 3 q11EdgeS003G031082F01AtanP3 q11EdgeS003G031082F01AtanP4 q11EdgeS003G031082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab682e15377b82ab : q11EdgeS003G031082F01AtanP5 = N3.frac (895237264178796448186697232187596901442417011928205154443867240597065233726239757640181450245018335127805869049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanP5_exact : (q11EdgeS003G031082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G031082F01AtanP5 = N3.frac (895237264178796448186697232187596901442417011928205154443867240597065233726239757640181450245018335127805869049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab682e15377b82ab
  have hBridge2 : q11EdgeS003G031082F01AtanP4 = N3.frac (57749804864713075802011142747347820891921828955158447032919377251121031257798692348078561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_950fa799b3a0367e
  have hBridge3 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge10 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57749804864713075802011142747347820891921828955158447032919377251121031257798692348078561 : Int) * (15501996349182717642009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (895237264178796448186697232187596901442417011928205154443867240597065233726239757640181450245018335127805869049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F01AtanP4 * (q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (895237264178796448186697232187596901442417011928205154443867240597065233726239757640181450245018335127805869049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (895237264178796448186697232187596901442417011928205154443867240597065233726239757640181450245018335127805869049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (895237264178796448186697232187596901442417011928205154443867240597065233726239757640181450245018335127805869049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F01AtanP4 * (q11EdgeS003G031082F01AtanDown ^ 2)) = q11EdgeS003G031082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01AtanDown ^ 2) 4 q11EdgeS003G031082F01AtanP4 q11EdgeS003G031082F01AtanP5 q11EdgeS003G031082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44917f6a9e6a986b : q11EdgeS003G031082F01AtanP6 = N3.frac (13877964800952026664953686052528790111310985835214278961625000361395992923291937625228748686542000983448976735871893724143544315279441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanP6_exact : (q11EdgeS003G031082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G031082F01AtanP6 = N3.frac (13877964800952026664953686052528790111310985835214278961625000361395992923291937625228748686542000983448976735871893724143544315279441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_44917f6a9e6a986b
  have hBridge2 : q11EdgeS003G031082F01AtanP5 = N3.frac (895237264178796448186697232187596901442417011928205154443867240597065233726239757640181450245018335127805869049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab682e15377b82ab
  have hBridge3 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124507013253 : Int) * (124507013253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15501996349182717642009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F01AtanDown ^ 2) = (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanDown) := pow_two q11EdgeS003G031082F01AtanDown
  have hBridge10 : (q11EdgeS003G031082F01AtanDown ^ 2) = N3.frac (15501996349182717642009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (895237264178796448186697232187596901442417011928205154443867240597065233726239757640181450245018335127805869049 : Int) * (15501996349182717642009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13877964800952026664953686052528790111310985835214278961625000361395992923291937625228748686542000983448976735871893724143544315279441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F01AtanP5 * (q11EdgeS003G031082F01AtanDown ^ 2)) = N3.frac (13877964800952026664953686052528790111310985835214278961625000361395992923291937625228748686542000983448976735871893724143544315279441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13877964800952026664953686052528790111310985835214278961625000361395992923291937625228748686542000983448976735871893724143544315279441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13877964800952026664953686052528790111310985835214278961625000361395992923291937625228748686542000983448976735871893724143544315279441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F01AtanP5 * (q11EdgeS003G031082F01AtanDown ^ 2)) = q11EdgeS003G031082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F01AtanDown ^ 2) 5 q11EdgeS003G031082F01AtanP5 q11EdgeS003G031082F01AtanP6 q11EdgeS003G031082F01AtanP5_exact hBridge19
def q11EdgeS003G031082F01AtanSeries : QI := ⟨((276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829 : Rat) / (715 * 2 ^ 520)), ((276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G031082F01AtanShifted : QI := ⟨((276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829 : Rat) / (715 * 2 ^ 520)), ((276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G031082F01AtanPositive : QI := ⟨((68250017554318073970285544599386717846956983766707961171320038788475719214202638053830342387450177613797026006170991080259922406993964937293899566961562122153312874424812489 : Rat) / (13637542724609375 * 2 ^ 520)), ((68250017554364272236504882223496563440650322846615742272476643881809824568039653490029592517963206590703714317854116434236839613810618257494764446500134213249904367565421623 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS003G031082F01AtanValue : QI := ⟨((400782484501 : Rat) / 274877906944), ((801564969003 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_16b1183ad87413f7 : q11EdgeS003G031082F01AtanSeries.lo = N3.frac (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3dcc56004a30bb1 : q11EdgeS003G031082F01AtanSeries.hi = N3.frac (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanSeries_exact : atser q11EdgeS003G031082F01AtanRatio = q11EdgeS003G031082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082F01AtanRatio q11EdgeS003G031082F01AtanDown q11EdgeS003G031082F01AtanUp q11EdgeS003G031082F01AtanH0 q11EdgeS003G031082F01AtanP6 q11EdgeS003G031082F01AtanSeries
    q11EdgeS003G031082F01AtanDown_exact q11EdgeS003G031082F01AtanUp_exact q11EdgeS003G031082F01AtanH0_exact q11EdgeS003G031082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F01AtanDown = N3.frac (124507013253) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G031082F01AtanUp = N3.frac (62253506627) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G031082F01AtanH0 = N3.frac (141421316983672554452151446067800914780755637260602747661666232000329512153027893918459753446397057265025357609482403009571) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eeb1d696b3d5cf31
  have hBridge7 : q11EdgeS003G031082F01AtanP6 = N3.frac (13877964800952026664953686052528790111310985835214278961625000361395992923291937625228748686542000983448976735871893724143544315279441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_44917f6a9e6a986b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124507013253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124507013253 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G031082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (124507013253 : Int) * (141421316983672554452151446067800914780755637260602747661666232000329512153027893918459753446397057265025357609482403009571 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (17607945787942832721786384249926803233173065717760326917879292307727599270004068552184346623697670833996712133264889949982943582844463 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanH0) = N3.frac (17607945787942832721786384249926803233173065717760326917879292307727599270004068552184346623697670833996712133264889949982943582844463) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124507013253 : Int) * (13877964800952026664953686052528790111310985835214278961625000361395992923291937625228748686542000983448976735871893724143544315279441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1727903947396801490990597979973403324553052258589519504769882998412460680481403490292405159871891259187420780102490552422147798136890170985431573 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanP6) = N3.frac (1727903947396801490990597979973403324553052258589519504769882998412460680481403490292405159871891259187420780102490552422147798136890170985431573) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1727903947396801490990597979973403324553052258589519504769882998412460680481403490292405159871891259187420780102490552422147798136890170985431573 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1727903947396801490990597979973403324553052258589519504769882998412460680481403490292405159871891259187420780102490552422147798136890170985431573 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanP6) / (13 : Rat)) = N3.frac (1727903947396801490990597979973403324553052258589519504769882998412460680481403490292405159871891259187420780102490552422147798136890170985431573) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((17607945787942832721786384249926803233173065717760326917879292307727599270004068552184346623697670833996712133264889949982943582844463 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1727903947396801490990597979973403324553052258589519504769882998412460680481403490292405159871891259187420780102490552422147798136890170985431573 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanH0) - ((q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanP6) / (13 : Rat))) = N3.frac (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((17607945787942832721786384249926803233173065717760326917879292307727599270004068552184346623697670833996712133264889949982943582844463 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1727903947396801490990597979973403324553052258589519504769882998412460680481403490292405159871891259187420780102490552422147798136890170985431573 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (276727103814538740013746757549948194591752741028091369472858629481688201754753243191944182493919613736241679739318750139056537837888699391978914371794534281859 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanH0) + ((q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanP6) / (13 : Rat))) = N3.frac (276727103814538740013746757549948194591752741028091369472858629481688201754753243191944182493919613736241679739318750139056537837888699391978914371794534281859) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62253506627 : Int) * 1099511627776 - (124507013253 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G031082F01AtanUp - q11EdgeS003G031082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((276727103814538740013746757549948194591752741028091369472858629481688201754753243191944182493919613736241679739318750139056537837888699391978914371794534281859 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanH0) + ((q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G031082F01AtanUp - q11EdgeS003G031082F01AtanDown)) = N3.frac (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G031082F01AtanSeries.lo = N3.frac (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16b1183ad87413f7
  have hBridge52 : q11EdgeS003G031082F01AtanSeries.hi = N3.frac (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3dcc56004a30bb1
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanH0) - ((q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanP6) / (13 : Rat))) = q11EdgeS003G031082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanH0) + ((q11EdgeS003G031082F01AtanDown * q11EdgeS003G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G031082F01AtanUp - q11EdgeS003G031082F01AtanDown)) = q11EdgeS003G031082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a2f20613c8e0c795 : q11EdgeS003G031082F01AtanShifted.lo = N3.frac (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af62395a833992f9 : q11EdgeS003G031082F01AtanShifted.hi = N3.frac (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanShifted_exact : atanS q11EdgeS003G031082F01AtanReduced = q11EdgeS003G031082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082F01AtanReduced q11EdgeS003G031082F01AtanRatio q11EdgeS003G031082F01AtanIndex q11EdgeS003G031082F01AtanSeries q11EdgeS003G031082F01AtanShifted
    q11EdgeS003G031082F01AtanIndex_exact q11EdgeS003G031082F01AtanRatio_exact q11EdgeS003G031082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F01AtanSeries.lo = N3.frac (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16b1183ad87413f7
  have hBridge5 : q11EdgeS003G031082F01AtanSeries.hi = N3.frac (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3dcc56004a30bb1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G031082F01AtanSeries.lo) = N3.frac (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G031082F01AtanSeries.hi) = N3.frac (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G031082F01AtanShifted.lo = N3.frac (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2f20613c8e0c795
  have hBridge17 : q11EdgeS003G031082F01AtanShifted.hi = N3.frac (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af62395a833992f9
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G031082F01AtanSeries.lo) = q11EdgeS003G031082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G031082F01AtanSeries.hi) = q11EdgeS003G031082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G031082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_134c2e38de4de4ec : q11EdgeS003G031082F01AtanPositive.lo = N3.frac (68250017554318073970285544599386717846956983766707961171320038788475719214202638053830342387450177613797026006170991080259922406993964937293899566961562122153312874424812489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6d3774be016bba2 : q11EdgeS003G031082F01AtanPositive.hi = N3.frac (68250017554364272236504882223496563440650322846615742272476643881809824568039653490029592517963206590703714317854116434236839613810618257494764446500134213249904367565421623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F01AtanPositive_exact : atanP q11EdgeS003G031082F01AtanMagnitude = q11EdgeS003G031082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082F01AtanMagnitude q11EdgeS003G031082F01AtanReduced q11EdgeS003G031082F01AtanShifted q11EdgeS003G031082F01AtanPositive
    q11EdgeS003G031082F01AtanReduced_exact q11EdgeS003G031082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F01AtanMagnitude = N3.frac (4947635607666480245221) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (1 : Int) * 560262680825000000000 < (4947635607666480245221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4387372926841480245220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082F01AtanShifted.lo = N3.frac (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2f20613c8e0c795
  have hBridge24 : q11EdgeS003G031082F01AtanShifted.hi = N3.frac (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af62395a833992f9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (276727103816770790227222691995386036611054854936701617144864083854552498980885383985200314912305632599932076498698026394808343573258944694589605495788531757699 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (68250017554318073970285544599386717846956983766707961171320038788475719214202638053830342387450177613797026006170991080259922406993964937293899566961562122153312874424812489 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082F01AtanShifted.hi) = N3.frac (68250017554318073970285544599386717846956983766707961171320038788475719214202638053830342387450177613797026006170991080259922406993964937293899566961562122153312874424812489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (276727103814348670579533109385939228813955666662390533724413782336163514624927872517091228109987449168655771700808133853245263877122263134183856452986136808829 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (68250017554364272236504882223496563440650322846615742272476643881809824568039653490029592517963206590703714317854116434236839613810618257494764446500134213249904367565421623 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082F01AtanShifted.lo) = N3.frac (68250017554364272236504882223496563440650322846615742272476643881809824568039653490029592517963206590703714317854116434236839613810618257494764446500134213249904367565421623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082F01AtanPositive.lo = N3.frac (68250017554318073970285544599386717846956983766707961171320038788475719214202638053830342387450177613797026006170991080259922406993964937293899566961562122153312874424812489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_134c2e38de4de4ec
  have hBridge46 : q11EdgeS003G031082F01AtanPositive.hi = N3.frac (68250017554364272236504882223496563440650322846615742272476643881809824568039653490029592517963206590703714317854116434236839613810618257494764446500134213249904367565421623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6d3774be016bba2
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (68250017554318073970285544599386717846956983766707961171320038788475719214202638053830342387450177613797026006170991080259922406993964937293899566961562122153312874424812489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (68250017554318073970285544599386717846956983766707961171320038788475719214202638053830342387450177613797026006170991080259922406993964937293899566961562122153312874424812489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082F01AtanShifted.hi) = q11EdgeS003G031082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (68250017554364272236504882223496563440650322846615742272476643881809824568039653490029592517963206590703714317854116434236839613810618257494764446500134213249904367565421623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (68250017554364272236504882223496563440650322846615742272476643881809824568039653490029592517963206590703714317854116434236839613810618257494764446500134213249904367565421623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082F01AtanShifted.lo) = q11EdgeS003G031082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082F01AtanValue_exact : atanI q11EdgeS003G031082F01AtanArgument = q11EdgeS003G031082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082F01AtanArgument q11EdgeS003G031082F01AtanMagnitude q11EdgeS003G031082F01AtanPositive q11EdgeS003G031082F01AtanValue
    q11EdgeS003G031082F01AtanMagnitude_exact q11EdgeS003G031082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F01AtanArgument = N3.frac (4947635607666480245221) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (0 : Int) * 560262680825000000000 ≤ (4947635607666480245221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4947635607666480245221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082F01AtanPositive.lo = N3.frac (68250017554318073970285544599386717846956983766707961171320038788475719214202638053830342387450177613797026006170991080259922406993964937293899566961562122153312874424812489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_134c2e38de4de4ec
  have hBridge10 : q11EdgeS003G031082F01AtanPositive.hi = N3.frac (68250017554364272236504882223496563440650322846615742272476643881809824568039653490029592517963206590703714317854116434236839613810618257494764446500134213249904367565421623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6d3774be016bba2
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1603129938004 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (68250017554318073970285544599386717846956983766707961171320038788475719214202638053830342387450177613797026006170991080259922406993964937293899566961562122153312874424812489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7165626811856215667791594741738258548160400753689364507923556505156579579233446653593409329663682366534166901234082644087704352019475171695087931183281589843059503964094464 rfl
  have hInt13 : (68250017554318073970285544599386717846956983766707961171320038788475719214202638053830342387450177613797026006170991080259922406993964937293899566961562122153312874424812489 : Int) * 1099511627776 < ((1603129938004 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39643858881058613073397017922896409328537580504726461981687510058618133709353399481237352990596747080723512681790026371344102416586685948967510013344795210156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS003G031082F01AtanPositive.lo) = N3.frac (1603129938004) 1099511627776 := root129_rdn_cert (1603129938004 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1603129938006 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (68250017554364272236504882223496563440650322846615742272476643881809824568039653490029592517963206590703714317854116434236839613810618257494764446500134213249904367565421623 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11151672010194291460139733826887962189580953996262120484107074555395155947722786189723583384332031759462883580426406826017632862141201035518045646992674258188546876477800447 rfl
  have hInt17 : (68250017554364272236504882223496563440650322846615742272476643881809824568039653490029592517963206590703714317854116434236839613810618257494764446500134213249904367565421623 : Int) * 1099511627776 ≤ (1603129938006 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35657813682720537281048878837746705687117027262153706005503992008379557340864059945107178935928397687794796002597702189414173906464960085144552297535402541811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS003G031082F01AtanPositive.hi) = N3.frac (1603129938006) 1099511627776 := root129_rup_cert (1603129938006 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082F01AtanValue.lo = N3.frac (400782484501) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G031082F01AtanValue.hi = N3.frac (801564969003) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1603129938004 : Int) * 274877906944 = (400782484501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082F01AtanPositive.lo) = q11EdgeS003G031082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603129938006 : Int) * 549755813888 = (801564969003 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082F01AtanPositive.hi) = q11EdgeS003G031082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082F01 : EV := ⟨⟨((2136158489407 : Rat) / 1099511627776), ((2136158489413 : Rat) / 1099511627776)⟩, ⟨((2956684094291 : Rat) / 2199023255552), ((2956684094293 : Rat) / 2199023255552)⟩, ⟨((400782484501 : Rat) / 274877906944), ((801564969003 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G031082F01AtU_exact : edge q11EdgeS003G031082F01U q11EdgeS003G031082Y = q11EdgeS003G031082F01 := by
  refine q11Edge082_exact q11EdgeS003G031082F01U q11EdgeS003G031082Y q11EdgeS003G031082F01LogArgument q11EdgeS003G031082F01AtanArgument q11EdgeS003G031082F01LogValue q11EdgeS003G031082F01AtanValue q11EdgeS003G031082F01
    q11EdgeS003G031082F01LogArgument_exact q11EdgeS003G031082F01AtanArgument_exact q11EdgeS003G031082F01LogValue_exact q11EdgeS003G031082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F01U = N3.frac (4947635607666480245221) (1297885322022877645000) := rfl
  have hBridge5 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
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
  have hInt17 : 0 < (1297885322022877645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1297885322022877644999 rfl
  have hInt18 : (0 : Int) * 1297885322022877645000 ≤ (4947635607666480245221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4947635607666480245221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082F01LogValue.lo = N3.frac (2956684094291) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G031082F01LogValue.hi = N3.frac (2956684094293) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2956684094291 : Int) * (2199023255552 : Int) = (2956684094291 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.lo) = N3.frac (2956684094291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2956684094293 : Int) * (2199023255552 : Int) = (2956684094293 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.hi) = N3.frac (2956684094293) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082F01AtanValue.lo = N3.frac (400782484501) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G031082F01AtanValue.hi = N3.frac (801564969003) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2956684094291 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (757660838739 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.lo) - (1 : Rat)) = N3.frac (757660838739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4947635607666480245221 : Int) * (757660838739 : Int) * (2854080006167904281131262935040000 : Int) = (3748629744279527361170117256416319 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.lo) - (1 : Rat))) = N3.frac (3748629744279527361170117256416319) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1114875002409337609816899584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (400782484501 : Int) * (1114875002409337609816899584 : Int) = (701698341231982101229140625 : Int) * 259577064404575529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082F01AtanValue.lo) = N3.frac (701698341231982101229140625) (1114875002409337609816899584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1114875002409337609816899584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3748629744279527361170117256416319 : Int) * 1114875002409337609816899584 + (701698341231982101229140625 : Int) * 2854080006167904281131262935040000) * (2854080006167904281131262935040000 : Int) = (5544977497833401540316717256416319 : Int) * 2854080006167904281131262935040000 * 1114875002409337609816899584 := rfl
  have hBridge57 : ((q11EdgeS003G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F01AtanValue.lo)) = N3.frac (5544977497833401540316717256416319) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2956684094293 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (757660838741 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.hi) - (1 : Rat)) = N3.frac (757660838741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4947635607666480245221 : Int) * (757660838741 : Int) * (2854080006167904281131262935040000 : Int) = (3748629744289422632385450216906761 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.hi) - (1 : Rat))) = N3.frac (3748629744289422632385450216906761) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2229750004818675219633799168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (801564969003 : Int) * (2229750004818675219633799168 : Int) = (1403396682465715023335859375 : Int) * 259577064404575529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082F01AtanValue.hi) = N3.frac (1403396682465715023335859375) (2229750004818675219633799168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2229750004818675219633799168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3748629744289422632385450216906761 : Int) * 2229750004818675219633799168 + (1403396682465715023335859375 : Int) * 2854080006167904281131262935040000) * (2854080006167904281131262935040000 : Int) = (5544977497845537862255350216906761 : Int) * 2854080006167904281131262935040000 * 2229750004818675219633799168 := rfl
  have hBridge77 : ((q11EdgeS003G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F01AtanValue.hi)) = N3.frac (5544977497845537862255350216906761) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2854080006167904281131262935040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2136158489407 : Int) * 2854080006167904281131262935040000 ≤ (5544977497833401540316717256416319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1743188868332596789880114898796544 rfl
  have hInt80 : (5544977497833401540316717256416319 : Int) * 1099511627776 < ((2136158489407 : Int)+1) * 2854080006167904281131262935040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1110891137835307491251148036243455 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F01AtanValue.lo))) = N3.frac (2136158489407) 1099511627776 := root129_rdn_cert (2136158489407 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2854080006167904281131262935040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2136158489413 : Int)-1) * 2854080006167904281131262935040000 < (5544977497845537862255350216906761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816815927452981753275578933313535 rfl
  have hInt84 : (5544977497845537862255350216906761 : Int) * 1099511627776 ≤ (2136158489413 : Int) * 2854080006167904281131262935040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2037264078714922527855684001726464 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F01AtanValue.hi))) = N3.frac (2136158489413) 1099511627776 := root129_rup_cert (2136158489413 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082F01.g.lo = N3.frac (2136158489407) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2136158489407 : Int) * 1099511627776 = (2136158489407 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F01AtanValue.lo))) = q11EdgeS003G031082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082F01.g.hi = N3.frac (2136158489413) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2136158489413 : Int) * 1099511627776 = (2136158489413 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F01AtanValue.hi))) = q11EdgeS003G031082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082F01.l.lo = N3.frac (2956684094291) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2956684094291 : Int) * 2199023255552 = (2956684094291 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.lo) = q11EdgeS003G031082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082F01.l.hi = N3.frac (2956684094293) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2956684094293 : Int) * 2199023255552 = (2956684094293 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F01LogValue.hi) = q11EdgeS003G031082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082F01.a.lo = N3.frac (400782484501) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (400782484501 : Int) * 274877906944 = (400782484501 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G031082F01AtanValue.lo = q11EdgeS003G031082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082F01.a.hi = N3.frac (801564969003) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (801564969003 : Int) * 549755813888 = (801564969003 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G031082F01AtanValue.hi = q11EdgeS003G031082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082F01_exact : edge (q11EdgeS003G031082X + frequencyEdge 1) q11EdgeS003G031082Y = q11EdgeS003G031082F01 := by
  rw [q11EdgeS003G031082F01U_exact]
  exact q11EdgeS003G031082F01AtU_exact

end Li2Lean.P0.Q11Data
end
