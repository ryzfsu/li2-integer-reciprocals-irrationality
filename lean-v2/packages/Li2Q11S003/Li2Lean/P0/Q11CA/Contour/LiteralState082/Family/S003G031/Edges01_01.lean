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
def q11EdgeS003G031082P01U : Rat := ((1257050314436792330423 : Rat) / 648942661011438822500)
def q11EdgeS003G031082P01LogArgument : Rat := ((1658649060906942424082991595560355211358929 : Rat) / 421126577280607200823844191660186506250000)
def q11EdgeS003G031082P01AtanArgument : Rat := ((1257050314436792330423 : Rat) / 280131340412500000000)
theorem q11EdgeS003G031082P01U_exact : q11EdgeS003G031082X - pinnedEdge 1 = q11EdgeS003G031082P01U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 32 - (12 : Int) * 1297885322022877645000) * (648942661011438822500 : Int) = (1257050314436792330423 : Int) * 1297885322022877645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G031082X - pinnedEdge 1) = N3.frac (1257050314436792330423) (648942661011438822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082P01U = N3.frac (1257050314436792330423) (648942661011438822500) := rfl
  have hInt9 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1257050314436792330423 : Int) * 648942661011438822500 = (1257050314436792330423 : Int) * 648942661011438822500 := rfl
  have hBridge12 : (q11EdgeS003G031082X - pinnedEdge 1) = q11EdgeS003G031082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082P01LogArgument_exact : q11EdgeS003G031082P01U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082P01LogArgument := by
  have hBridge1 : q11EdgeS003G031082P01U = N3.frac (1257050314436792330423) (648942661011438822500) := rfl
  have hInt2 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257050314436792330423 : Int) * (1257050314436792330423 : Int) * (421126577280607200823844191660186506250000 : Int) = (1580175493025638468412835345560355211358929 : Int) * 648942661011438822500 * 648942661011438822500 := rfl
  have hBridge6 : (q11EdgeS003G031082P01U * q11EdgeS003G031082P01U) = N3.frac (1580175493025638468412835345560355211358929) (421126577280607200823844191660186506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01U ^ 2) = (q11EdgeS003G031082P01U * q11EdgeS003G031082P01U) := pow_two q11EdgeS003G031082P01U
  have hBridge8 : (q11EdgeS003G031082P01U ^ 2) = N3.frac (1580175493025638468412835345560355211358929) (421126577280607200823844191660186506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt10 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112052536165000000 : Int) * (112052536165000000 : Int) * (67380252364897152131815070665629841 : Int) = (12555770861008632907225000000000000 : Int) * 259577064404575529 * 259577064404575529 := rfl
  have hBridge14 : (q11EdgeS003G031082Y * q11EdgeS003G031082Y) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G031082Y ^ 2) = (q11EdgeS003G031082Y * q11EdgeS003G031082Y) := pow_two q11EdgeS003G031082Y
  have hBridge16 : (q11EdgeS003G031082Y ^ 2) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := hBridge15.trans hBridge14
  have hInt17 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1580175493025638468412835345560355211358929 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 421126577280607200823844191660186506250000) * (421126577280607200823844191660186506250000 : Int) = (1658649060906942424082991595560355211358929 : Int) * 421126577280607200823844191660186506250000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082P01U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (1658649060906942424082991595560355211358929) (421126577280607200823844191660186506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082P01LogArgument = N3.frac (1658649060906942424082991595560355211358929) (421126577280607200823844191660186506250000) := rfl
  have hInt23 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1658649060906942424082991595560355211358929 : Int) * 421126577280607200823844191660186506250000 = (1658649060906942424082991595560355211358929 : Int) * 421126577280607200823844191660186506250000 := rfl
  have hBridge26 : ((q11EdgeS003G031082P01U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082P01AtanArgument_exact : q11EdgeS003G031082P01U / q11EdgeS003G031082Y = q11EdgeS003G031082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G031082P01U = N3.frac (1257050314436792330423) (648942661011438822500) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1257050314436792330423 : Int) * 259577064404575529 * (280131340412500000000 : Int) = (1257050314436792330423 : Int) * 648942661011438822500 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082P01U / q11EdgeS003G031082Y) = N3.frac (1257050314436792330423) (280131340412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082P01AtanArgument = N3.frac (1257050314436792330423) (280131340412500000000) := rfl
  have hInt10 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1257050314436792330423 : Int) * 280131340412500000000 = (1257050314436792330423 : Int) * 280131340412500000000 := rfl
  have hBridge13 : (q11EdgeS003G031082P01U / q11EdgeS003G031082Y) = q11EdgeS003G031082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082P01LogK : Int := 2
def q11EdgeS003G031082P01LogDown : Rat := ((1082634074441 : Rat) / 1099511627776)
def q11EdgeS003G031082P01LogUp : Rat := ((541317037221 : Rat) / 549755813888)
def q11EdgeS003G031082P01LogY : Rat := ((-16877553335 : Rat) / 2182145702217)
theorem q11EdgeS003G031082P01LogK_exact : logRed q11EdgeS003G031082P01LogArgument = q11EdgeS003G031082P01LogK := by
  have hBridge1 : q11EdgeS003G031082P01LogArgument = N3.frac (1658649060906942424082991595560355211358929) (421126577280607200823844191660186506250000) := rfl
  have hInt2 : (421126577280607200823844191660186506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-135940598544715815551825754099520695870831 : Int) * 1658649060906942424082991595560355211358929 + (535415616775663802160877241363994729870970 : Int) * 421126577280607200823844191660186506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082P01LogArgument.num = (1658649060906942424082991595560355211358929 : Int) ∧ q11EdgeS003G031082P01LogArgument.den = (421126577280607200823844191660186506250000 : Nat) := N3.canonical hInt2 (-135940598544715815551825754099520695870831) (535415616775663802160877241363994729870970) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1658649060906942424082991595560355211358929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1658649060906942424082991595560355211358929 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1658649060906942424082991595560355211358929 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 421126577280607200823844191660186506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (421126577280607200823844191660186506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 421126577280607200823844191660186506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1658649060906942424082991595560355211358929 : Int) * 1 * (1684506309122428803295376766640746025000000 : Int) = (1658649060906942424082991595560355211358929 : Int) * 421126577280607200823844191660186506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082P01LogArgument / pow2z (2 : Int)) = N3.frac (1658649060906942424082991595560355211358929) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1658649060906942424082991595560355211358929 : Int) * 3 ≤ (4 : Int) * 1684506309122428803295376766640746025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1762078053768887940932532279881918465923213 rfl
  have hBridge42 : (q11EdgeS003G031082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt45 : (2 : Int) * 1684506309122428803295376766640746025000000 ≤ (1658649060906942424082991595560355211358929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1606934564475969665658221253399573584076787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G031082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G031082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1658649060906942424082991595560355211358929 : Int) - (Nat.log2 421126577280607200823844191660186506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G031082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G031082P01LogDown_exact : rdn (q11EdgeS003G031082P01LogArgument / pow2z q11EdgeS003G031082P01LogK) = q11EdgeS003G031082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G031082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P01LogArgument = N3.frac (1658649060906942424082991595560355211358929) (421126577280607200823844191660186506250000) := rfl
  have hInt10 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1658649060906942424082991595560355211358929 : Int) * 1 * (1684506309122428803295376766640746025000000 : Int) = (1658649060906942424082991595560355211358929 : Int) * 421126577280607200823844191660186506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P01LogArgument / pow2z q11EdgeS003G031082P01LogK) = N3.frac (1658649060906942424082991595560355211358929) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1684506309122428803295376766640746025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1082634074441 : Int) * 1684506309122428803295376766640746025000000 ≤ (1658649060906942424082991595560355211358929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140289152991916863814295760395702757011904 rfl
  have hInt18 : (1658649060906942424082991595560355211358929 : Int) * 1099511627776 < ((1082634074441 : Int)+1) * 1684506309122428803295376766640746025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1544217156130511939481081006245043267988095 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082P01LogArgument / pow2z q11EdgeS003G031082P01LogK)) = N3.frac (1082634074441) 1099511627776 := root129_rdn_cert (1082634074441 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P01LogDown = N3.frac (1082634074441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082634074441 : Int) * 1099511627776 = (1082634074441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082P01LogArgument / pow2z q11EdgeS003G031082P01LogK)) = q11EdgeS003G031082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P01LogUp_exact : rup (q11EdgeS003G031082P01LogArgument / pow2z q11EdgeS003G031082P01LogK) = q11EdgeS003G031082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G031082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P01LogArgument = N3.frac (1658649060906942424082991595560355211358929) (421126577280607200823844191660186506250000) := rfl
  have hInt10 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1658649060906942424082991595560355211358929 : Int) * 1 * (1684506309122428803295376766640746025000000 : Int) = (1658649060906942424082991595560355211358929 : Int) * 421126577280607200823844191660186506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P01LogArgument / pow2z q11EdgeS003G031082P01LogK) = N3.frac (1658649060906942424082991595560355211358929) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1684506309122428803295376766640746025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1082634074442 : Int)-1) * 1684506309122428803295376766640746025000000 < (1658649060906942424082991595560355211358929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140289152991916863814295760395702757011903 rfl
  have hInt18 : (1658649060906942424082991595560355211358929 : Int) * 1099511627776 ≤ (1082634074442 : Int) * 1684506309122428803295376766640746025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1544217156130511939481081006245043267988096 rfl
  have hBridge19 : (rup (q11EdgeS003G031082P01LogArgument / pow2z q11EdgeS003G031082P01LogK)) = N3.frac (1082634074442) 1099511627776 := root129_rup_cert (1082634074442 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P01LogUp = N3.frac (541317037221) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082634074442 : Int) * 549755813888 = (541317037221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082P01LogArgument / pow2z q11EdgeS003G031082P01LogK)) = q11EdgeS003G031082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P01LogY_exact : logCoordinate q11EdgeS003G031082P01LogDown = q11EdgeS003G031082P01LogY := by
  have hBridge1 : q11EdgeS003G031082P01LogDown = N3.frac (1082634074441) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1082634074441 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-16877553335 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082P01LogDown - (1 : Rat)) = N3.frac (-16877553335) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1082634074441 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2182145702217 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082P01LogDown + (1 : Rat)) = N3.frac (2182145702217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-16877553335 : Int) * 1099511627776 * (2182145702217 : Int) = (-16877553335 : Int) * 1099511627776 * (2182145702217 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082P01LogDown - (1 : Rat)) / (q11EdgeS003G031082P01LogDown + (1 : Rat))) = N3.frac (-16877553335) (2182145702217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082P01LogDown = ((q11EdgeS003G031082P01LogDown - (1 : Rat)) / (q11EdgeS003G031082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082P01LogDown = N3.frac (-16877553335) (2182145702217) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt23 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-16877553335 : Int) * 2182145702217 = (-16877553335 : Int) * 2182145702217 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082P01LogDown = q11EdgeS003G031082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082P01LogH0 : Rat := ((6981891130051046033931687580587915855614814931768310204721480486912280065342743226396322684165699729551298377768917957095124 : Rat) / 6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799)
def q11EdgeS003G031082P01LogH1 : Rat := ((488755047635353677118919634555816960150576625026316374215400844858501766711749908750751078204174877 : Rat) / 1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391)
def q11EdgeS003G031082P01LogH2 : Rat := ((307927154856509780860416637931091978104653918638275134962566210736136646944 : Rat) / 1539569986826119187138928349390568510882125208613557840672158883087525786595)
def q11EdgeS003G031082P01LogH3 : Rat := ((9238130833088877893092602829767924229126844275253 : Rat) / 64663907053131589623837010902292081399096998274071)
def q11EdgeS003G031082P01LogH4 : Rat := ((646690397395117856203284 : Rat) / 5819928724749484936207331)
def q11EdgeS003G031082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P01LogP1 : Rat := ((284851806575769622225 : Rat) / 4761759865704124038715089)
def q11EdgeS003G031082P01LogP2 : Rat := ((81140551709479669792968634577119213950625 : Rat) / 22674357018630557400566224602102418152930116277921)
def q11EdgeS003G031082P01LogP3 : Rat := ((23113032740999936065705949088661749062877928523890306052640625 : Rat) / 107969843231961605331820949178039869594330858785885874540644908684060249969)
def q11EdgeS003G031082P01LogP4 : Rat := ((6583789131718744163960463720150020428393443786310040502478286503487273619937890625 : Rat) / 514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241)
def q11EdgeS003G031082P01LogP5 : Rat := ((1875404228284001940334860295517151565951361523472018905574593033140147385033649429608566263119619140625 : Rat) / 2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449)
def q11EdgeS003G031082P01LogP6 : Rat := ((534212282486535017650136657133523829885035656255798572812951088825730210982231976156515924119105633179462281333535400390625 : Rat) / 11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961)
theorem q11EdgeS003G031082P01LogH6_exact : hsum (q11EdgeS003G031082P01LogY ^ 2) 6 0 = q11EdgeS003G031082P01LogH6 := by
  have hBridge1 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt2 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge6 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge8 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082P01LogH5_exact : hsum (q11EdgeS003G031082P01LogY ^ 2) 5 1 = q11EdgeS003G031082P01LogH5 := by
  have hBridge1 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt2 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge6 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge8 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284851806575769622225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4761759865704124038715089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH6)) = q11EdgeS003G031082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 5 0 q11EdgeS003G031082P01LogH6 q11EdgeS003G031082P01LogH5 q11EdgeS003G031082P01LogH6_exact hBridge32
theorem q11EdgeS003G031082P01LogH4_exact : hsum (q11EdgeS003G031082P01LogY ^ 2) 4 2 = q11EdgeS003G031082P01LogH4 := by
  have hBridge1 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt2 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge6 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge8 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P01LogH4 = N3.frac (646690397395117856203284) (5819928724749484936207331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52379358522745364425865979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284851806575769622225 : Int) * (1 : Int) * (52379358522745364425865979 : Int) = (284851806575769622225 : Int) * 4761759865704124038715089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH5) = N3.frac (284851806575769622225) (52379358522745364425865979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52379358522745364425865979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5819928724749484936207331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52379358522745364425865979 + (284851806575769622225 : Int) * 9) * (5819928724749484936207331 : Int) = (646690397395117856203284 : Int) * 9 * 52379358522745364425865979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH5)) = N3.frac (646690397395117856203284) (5819928724749484936207331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5819928724749484936207331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5819928724749484936207331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (646690397395117856203284 : Int) * 5819928724749484936207331 = (646690397395117856203284 : Int) * 5819928724749484936207331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH5)) = q11EdgeS003G031082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 4 1 q11EdgeS003G031082P01LogH5 q11EdgeS003G031082P01LogH4 q11EdgeS003G031082P01LogH5_exact hBridge32
theorem q11EdgeS003G031082P01LogH3_exact : hsum (q11EdgeS003G031082P01LogY ^ 2) 3 3 = q11EdgeS003G031082P01LogH3 := by
  have hBridge1 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt2 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge6 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge8 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P01LogH3 = N3.frac (9238130833088877893092602829767924229126844275253) (64663907053131589623837010902292081399096998274071) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P01LogH4 = N3.frac (646690397395117856203284) (5819928724749484936207331) := rfl
  have hInt19 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5819928724749484936207331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9237701007590227089119572986041725914156714039153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284851806575769622225 : Int) * (646690397395117856203284 : Int) * (9237701007590227089119572986041725914156714039153 : Int) = (61403642664400567575691960885473567161462300 : Int) * 4761759865704124038715089 * 5819928724749484936207331 := rfl
  have hBridge23 : ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH4) = N3.frac (61403642664400567575691960885473567161462300) (9237701007590227089119572986041725914156714039153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9237701007590227089119572986041725914156714039153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64663907053131589623837010902292081399096998274071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9237701007590227089119572986041725914156714039153 + (61403642664400567575691960885473567161462300 : Int) * 7) * (64663907053131589623837010902292081399096998274071 : Int) = (9238130833088877893092602829767924229126844275253 : Int) * 7 * 9237701007590227089119572986041725914156714039153 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH4)) = N3.frac (9238130833088877893092602829767924229126844275253) (64663907053131589623837010902292081399096998274071) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64663907053131589623837010902292081399096998274071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64663907053131589623837010902292081399096998274071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9238130833088877893092602829767924229126844275253 : Int) * 64663907053131589623837010902292081399096998274071 = (9238130833088877893092602829767924229126844275253 : Int) * 64663907053131589623837010902292081399096998274071 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH4)) = q11EdgeS003G031082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 3 2 q11EdgeS003G031082P01LogH4 q11EdgeS003G031082P01LogH3 q11EdgeS003G031082P01LogH4_exact hBridge32
theorem q11EdgeS003G031082P01LogH2_exact : hsum (q11EdgeS003G031082P01LogY ^ 2) 2 4 = q11EdgeS003G031082P01LogH2 := by
  have hBridge1 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt2 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge6 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge8 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P01LogH2 = N3.frac (307927154856509780860416637931091978104653918638275134962566210736136646944) (1539569986826119187138928349390568510882125208613557840672158883087525786595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P01LogH3 = N3.frac (9238130833088877893092602829767924229126844275253) (64663907053131589623837010902292081399096998274071) := rfl
  have hInt19 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64663907053131589623837010902292081399096998274071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307913997365223837427785669878113702176425041722711568134431776617505157319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284851806575769622225 : Int) * (9238130833088877893092602829767924229126844275253 : Int) * (307913997365223837427785669878113702176425041722711568134431776617505157319 : Int) = (2631498257188686526193610595655185645775383112713365626886823726297925 : Int) * 4761759865704124038715089 * 64663907053131589623837010902292081399096998274071 := rfl
  have hBridge23 : ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH3) = N3.frac (2631498257188686526193610595655185645775383112713365626886823726297925) (307913997365223837427785669878113702176425041722711568134431776617505157319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307913997365223837427785669878113702176425041722711568134431776617505157319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1539569986826119187138928349390568510882125208613557840672158883087525786595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 307913997365223837427785669878113702176425041722711568134431776617505157319 + (2631498257188686526193610595655185645775383112713365626886823726297925 : Int) * 5) * (1539569986826119187138928349390568510882125208613557840672158883087525786595 : Int) = (307927154856509780860416637931091978104653918638275134962566210736136646944 : Int) * 5 * 307913997365223837427785669878113702176425041722711568134431776617505157319 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH3)) = N3.frac (307927154856509780860416637931091978104653918638275134962566210736136646944) (1539569986826119187138928349390568510882125208613557840672158883087525786595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1539569986826119187138928349390568510882125208613557840672158883087525786595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1539569986826119187138928349390568510882125208613557840672158883087525786595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307927154856509780860416637931091978104653918638275134962566210736136646944 : Int) * 1539569986826119187138928349390568510882125208613557840672158883087525786595 = (307927154856509780860416637931091978104653918638275134962566210736136646944 : Int) * 1539569986826119187138928349390568510882125208613557840672158883087525786595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH3)) = q11EdgeS003G031082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 2 3 q11EdgeS003G031082P01LogH3 q11EdgeS003G031082P01LogH2 q11EdgeS003G031082P01LogH3_exact hBridge32
theorem q11EdgeS003G031082P01LogH1_exact : hsum (q11EdgeS003G031082P01LogY ^ 2) 1 5 = q11EdgeS003G031082P01LogH1 := by
  have hBridge1 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt2 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge6 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge8 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P01LogH1 = N3.frac (488755047635353677118919634555816960150576625026316374215400844858501766711749908750751078204174877) (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P01LogH2 = N3.frac (307927154856509780860416637931091978104653918638275134962566210736136646944) (1539569986826119187138928349390568510882125208613557840672158883087525786595) := rfl
  have hInt19 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1539569986826119187138928349390568510882125208613557840672158883087525786595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284851806575769622225 : Int) * (307927154856509780860416637931091978104653918638275134962566210736136646944 : Int) * (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 : Int) = (17542721270922716711861124767027855318582511908826858233541257681154550003375583446185016146080 : Int) * 4761759865704124038715089 * 1539569986826119187138928349390568510882125208613557840672158883087525786595 := rfl
  have hBridge23 : ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH2) = N3.frac (17542721270922716711861124767027855318582511908826858233541257681154550003375583446185016146080) (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 + (17542721270922716711861124767027855318582511908826858233541257681154550003375583446185016146080 : Int) * 3) * (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 : Int) = (488755047635353677118919634555816960150576625026316374215400844858501766711749908750751078204174877 : Int) * 3 * 1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH2)) = N3.frac (488755047635353677118919634555816960150576625026316374215400844858501766711749908750751078204174877) (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (488755047635353677118919634555816960150576625026316374215400844858501766711749908750751078204174877 : Int) * 1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 = (488755047635353677118919634555816960150576625026316374215400844858501766711749908750751078204174877 : Int) * 1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH2)) = q11EdgeS003G031082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 1 4 q11EdgeS003G031082P01LogH2 q11EdgeS003G031082P01LogH1 q11EdgeS003G031082P01LogH2_exact hBridge32
theorem q11EdgeS003G031082P01LogH0_exact : hsum (q11EdgeS003G031082P01LogY ^ 2) 0 6 = q11EdgeS003G031082P01LogH0 := by
  have hBridge1 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt2 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge6 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge8 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P01LogH0 = N3.frac (6981891130051046033931687580587915855614814931768310204721480486912280065342743226396322684165699729551298377768917957095124) (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P01LogH1 = N3.frac (488755047635353677118919634555816960150576625026316374215400844858501766711749908750751078204174877) (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391) := rfl
  have hInt19 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (284851806575769622225 : Int) * (488755047635353677118919634555816960150576625026316374215400844858501766711749908750751078204174877 : Int) * (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 : Int) = (139222758291956833513634600901109453292659570402276399229946423137203117923158038727105973913004620435907062348125841325 : Int) * 4761759865704124038715089 * 1466212514742248263206623320293149796885774127543222642071501910802461836485239599501914679564086391 := rfl
  have hBridge23 : ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH1) = N3.frac (139222758291956833513634600901109453292659570402276399229946423137203117923158038727105973913004620435907062348125841325) (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 + (139222758291956833513634600901109453292659570402276399229946423137203117923158038727105973913004620435907062348125841325 : Int) * 1) * (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 : Int) = (6981891130051046033931687580587915855614814931768310204721480486912280065342743226396322684165699729551298377768917957095124 : Int) * 1 * 6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH1)) = N3.frac (6981891130051046033931687580587915855614814931768310204721480486912280065342743226396322684165699729551298377768917957095124) (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6981891130051046033931687580587915855614814931768310204721480486912280065342743226396322684165699729551298377768917957095124 : Int) * 6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 = (6981891130051046033931687580587915855614814931768310204721480486912280065342743226396322684165699729551298377768917957095124 : Int) * 6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P01LogY ^ 2) * q11EdgeS003G031082P01LogH1)) = q11EdgeS003G031082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 0 5 q11EdgeS003G031082P01LogH1 q11EdgeS003G031082P01LogH0 q11EdgeS003G031082P01LogH1_exact hBridge32
theorem q11EdgeS003G031082P01LogP0_exact : (q11EdgeS003G031082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P01LogP0 := by
  have hBridge1 : q11EdgeS003G031082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082P01LogP1_exact : (q11EdgeS003G031082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P01LogP1 := by
  have hBridge1 : q11EdgeS003G031082P01LogP1 = N3.frac (284851806575769622225) (4761759865704124038715089) := rfl
  have hBridge2 : q11EdgeS003G031082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt4 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge8 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge10 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (284851806575769622225 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 1 * 4761759865704124038715089 := rfl
  have hBridge15 : (q11EdgeS003G031082P01LogP0 * (q11EdgeS003G031082P01LogY ^ 2)) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (284851806575769622225 : Int) * 4761759865704124038715089 = (284851806575769622225 : Int) * 4761759865704124038715089 := rfl
  have hBridge19 : (q11EdgeS003G031082P01LogP0 * (q11EdgeS003G031082P01LogY ^ 2)) = q11EdgeS003G031082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 0 q11EdgeS003G031082P01LogP0 q11EdgeS003G031082P01LogP1 q11EdgeS003G031082P01LogP0_exact hBridge19
theorem q11EdgeS003G031082P01LogP2_exact : (q11EdgeS003G031082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P01LogP2 := by
  have hBridge1 : q11EdgeS003G031082P01LogP2 = N3.frac (81140551709479669792968634577119213950625) (22674357018630557400566224602102418152930116277921) := rfl
  have hBridge2 : q11EdgeS003G031082P01LogP1 = N3.frac (284851806575769622225) (4761759865704124038715089) := rfl
  have hBridge3 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt4 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge8 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge10 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge9.trans hBridge8
  have hInt11 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22674357018630557400566224602102418152930116277921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (284851806575769622225 : Int) * (284851806575769622225 : Int) * (22674357018630557400566224602102418152930116277921 : Int) = (81140551709479669792968634577119213950625 : Int) * 4761759865704124038715089 * 4761759865704124038715089 := rfl
  have hBridge15 : (q11EdgeS003G031082P01LogP1 * (q11EdgeS003G031082P01LogY ^ 2)) = N3.frac (81140551709479669792968634577119213950625) (22674357018630557400566224602102418152930116277921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22674357018630557400566224602102418152930116277921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22674357018630557400566224602102418152930116277921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81140551709479669792968634577119213950625 : Int) * 22674357018630557400566224602102418152930116277921 = (81140551709479669792968634577119213950625 : Int) * 22674357018630557400566224602102418152930116277921 := rfl
  have hBridge19 : (q11EdgeS003G031082P01LogP1 * (q11EdgeS003G031082P01LogY ^ 2)) = q11EdgeS003G031082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 1 q11EdgeS003G031082P01LogP1 q11EdgeS003G031082P01LogP2 q11EdgeS003G031082P01LogP1_exact hBridge19
theorem q11EdgeS003G031082P01LogP3_exact : (q11EdgeS003G031082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P01LogP3 := by
  have hBridge1 : q11EdgeS003G031082P01LogP3 = N3.frac (23113032740999936065705949088661749062877928523890306052640625) (107969843231961605331820949178039869594330858785885874540644908684060249969) := rfl
  have hBridge2 : q11EdgeS003G031082P01LogP2 = N3.frac (81140551709479669792968634577119213950625) (22674357018630557400566224602102418152930116277921) := rfl
  have hBridge3 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt4 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge8 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge10 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge9.trans hBridge8
  have hInt11 : (22674357018630557400566224602102418152930116277921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107969843231961605331820949178039869594330858785885874540644908684060249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81140551709479669792968634577119213950625 : Int) * (284851806575769622225 : Int) * (107969843231961605331820949178039869594330858785885874540644908684060249969 : Int) = (23113032740999936065705949088661749062877928523890306052640625 : Int) * 22674357018630557400566224602102418152930116277921 * 4761759865704124038715089 := rfl
  have hBridge15 : (q11EdgeS003G031082P01LogP2 * (q11EdgeS003G031082P01LogY ^ 2)) = N3.frac (23113032740999936065705949088661749062877928523890306052640625) (107969843231961605331820949178039869594330858785885874540644908684060249969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107969843231961605331820949178039869594330858785885874540644908684060249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107969843231961605331820949178039869594330858785885874540644908684060249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23113032740999936065705949088661749062877928523890306052640625 : Int) * 107969843231961605331820949178039869594330858785885874540644908684060249969 = (23113032740999936065705949088661749062877928523890306052640625 : Int) * 107969843231961605331820949178039869594330858785885874540644908684060249969 := rfl
  have hBridge19 : (q11EdgeS003G031082P01LogP2 * (q11EdgeS003G031082P01LogY ^ 2)) = q11EdgeS003G031082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 2 q11EdgeS003G031082P01LogP2 q11EdgeS003G031082P01LogP3 q11EdgeS003G031082P01LogP2_exact hBridge19
theorem q11EdgeS003G031082P01LogP4_exact : (q11EdgeS003G031082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P01LogP4 := by
  have hBridge1 : q11EdgeS003G031082P01LogP4 = N3.frac (6583789131718744163960463720150020428393443786310040502478286503487273619937890625) (514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241) := rfl
  have hBridge2 : q11EdgeS003G031082P01LogP3 = N3.frac (23113032740999936065705949088661749062877928523890306052640625) (107969843231961605331820949178039869594330858785885874540644908684060249969) := rfl
  have hBridge3 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt4 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge8 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge10 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge9.trans hBridge8
  have hInt11 : (107969843231961605331820949178039869594330858785885874540644908684060249969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23113032740999936065705949088661749062877928523890306052640625 : Int) * (284851806575769622225 : Int) * (514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241 : Int) = (6583789131718744163960463720150020428393443786310040502478286503487273619937890625 : Int) * 107969843231961605331820949178039869594330858785885874540644908684060249969 * 4761759865704124038715089 := rfl
  have hBridge15 : (q11EdgeS003G031082P01LogP3 * (q11EdgeS003G031082P01LogY ^ 2)) = N3.frac (6583789131718744163960463720150020428393443786310040502478286503487273619937890625) (514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6583789131718744163960463720150020428393443786310040502478286503487273619937890625 : Int) * 514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241 = (6583789131718744163960463720150020428393443786310040502478286503487273619937890625 : Int) * 514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241 := rfl
  have hBridge19 : (q11EdgeS003G031082P01LogP3 * (q11EdgeS003G031082P01LogY ^ 2)) = q11EdgeS003G031082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 3 q11EdgeS003G031082P01LogP3 q11EdgeS003G031082P01LogP4 q11EdgeS003G031082P01LogP3_exact hBridge19
theorem q11EdgeS003G031082P01LogP5_exact : (q11EdgeS003G031082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P01LogP5 := by
  have hBridge1 : q11EdgeS003G031082P01LogP5 = N3.frac (1875404228284001940334860295517151565951361523472018905574593033140147385033649429608566263119619140625) (2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449) := rfl
  have hBridge2 : q11EdgeS003G031082P01LogP4 = N3.frac (6583789131718744163960463720150020428393443786310040502478286503487273619937890625) (514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241) := rfl
  have hBridge3 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt4 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge8 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge10 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge9.trans hBridge8
  have hInt11 : (514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6583789131718744163960463720150020428393443786310040502478286503487273619937890625 : Int) * (284851806575769622225 : Int) * (2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449 : Int) = (1875404228284001940334860295517151565951361523472018905574593033140147385033649429608566263119619140625 : Int) * 514126466208320819565958826596299279427479239528143004362734436255408695910408690734437614912082241 * 4761759865704124038715089 := rfl
  have hBridge15 : (q11EdgeS003G031082P01LogP4 * (q11EdgeS003G031082P01LogY ^ 2)) = N3.frac (1875404228284001940334860295517151565951361523472018905574593033140147385033649429608566263119619140625) (2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1875404228284001940334860295517151565951361523472018905574593033140147385033649429608566263119619140625 : Int) * 2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449 = (1875404228284001940334860295517151565951361523472018905574593033140147385033649429608566263119619140625 : Int) * 2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449 := rfl
  have hBridge19 : (q11EdgeS003G031082P01LogP4 * (q11EdgeS003G031082P01LogY ^ 2)) = q11EdgeS003G031082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 4 q11EdgeS003G031082P01LogP4 q11EdgeS003G031082P01LogP5 q11EdgeS003G031082P01LogP4_exact hBridge19
theorem q11EdgeS003G031082P01LogP6_exact : (q11EdgeS003G031082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P01LogP6 := by
  have hBridge1 : q11EdgeS003G031082P01LogP6 = N3.frac (534212282486535017650136657133523829885035656255798572812951088825730210982231976156515924119105633179462281333535400390625) (11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961) := rfl
  have hBridge2 : q11EdgeS003G031082P01LogP5 = N3.frac (1875404228284001940334860295517151565951361523472018905574593033140147385033649429608566263119619140625) (2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449) := rfl
  have hBridge3 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hInt4 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge8 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge10 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge9.trans hBridge8
  have hInt11 : (2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1875404228284001940334860295517151565951361523472018905574593033140147385033649429608566263119619140625 : Int) * (284851806575769622225 : Int) * (11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961 : Int) = (534212282486535017650136657133523829885035656255798572812951088825730210982231976156515924119105633179462281333535400390625 : Int) * 2448146772687069611450009045995446729173520796744720961879230709002686458182729114878637410534782358092640087130875135634449 * 4761759865704124038715089 := rfl
  have hBridge15 : (q11EdgeS003G031082P01LogP5 * (q11EdgeS003G031082P01LogY ^ 2)) = N3.frac (534212282486535017650136657133523829885035656255798572812951088825730210982231976156515924119105633179462281333535400390625) (11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (534212282486535017650136657133523829885035656255798572812951088825730210982231976156515924119105633179462281333535400390625 : Int) * 11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961 = (534212282486535017650136657133523829885035656255798572812951088825730210982231976156515924119105633179462281333535400390625 : Int) * 11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961 := rfl
  have hBridge19 : (q11EdgeS003G031082P01LogP5 * (q11EdgeS003G031082P01LogY ^ 2)) = q11EdgeS003G031082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01LogY ^ 2) 5 q11EdgeS003G031082P01LogP5 q11EdgeS003G031082P01LogP6 q11EdgeS003G031082P01LogP5_exact hBridge19
def q11EdgeS003G031082P01LogPositive : QI := ⟨((376809584899 : Rat) / 274877906944), ((753619169799 : Rat) / 549755813888)⟩
theorem q11EdgeS003G031082P01LogPositive_exact : logPos q11EdgeS003G031082P01LogArgument q11EdgeS003G031082P01LogK = q11EdgeS003G031082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082P01LogArgument q11EdgeS003G031082P01LogK q11EdgeS003G031082P01LogDown q11EdgeS003G031082P01LogUp q11EdgeS003G031082P01LogY q11EdgeS003G031082P01LogH0 q11EdgeS003G031082P01LogP6 q11EdgeS003G031082P01LogPositive
    q11EdgeS003G031082P01LogDown_exact q11EdgeS003G031082P01LogUp_exact q11EdgeS003G031082P01LogY_exact q11EdgeS003G031082P01LogH0_exact q11EdgeS003G031082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P01LogDown = N3.frac (1082634074441) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G031082P01LogUp = N3.frac (541317037221) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G031082P01LogY = N3.frac (-16877553335) (2182145702217) := rfl
  have hBridge7 : q11EdgeS003G031082P01LogH0 = N3.frac (6981891130051046033931687580587915855614814931768310204721480486912280065342743226396322684165699729551298377768917957095124) (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799) := rfl
  have hBridge8 : q11EdgeS003G031082P01LogP6 = N3.frac (534212282486535017650136657133523829885035656255798572812951088825730210982231976156515924119105633179462281333535400390625) (11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1082634074441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1082634074440 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2182145702217 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182145702216 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-16877553335 : Int) * 1 < (0 : Int) * 2182145702217 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16877553334 rfl
  have hBridge16 : q11EdgeS003G031082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G031082P01LogY) = N3.frac (16877553335) (2182145702217) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16877553335) (2182145702217))
  have hInt18 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-16877553335 : Int) * (6981891130051046033931687580587915855614814931768310204721480486912280065342743226396322684165699729551298377768917957095124 : Int) * (15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383 : Int) = (-117837239926599950710222276887929660509631198227074041343011555738023776269279433858713915949876957163097113989293891126112196978438540 : Int) * 2182145702217 * 6981751907292754077098173945987014746161522272197907928322250540489142862224820068357595578191786724930862470706569831253799 := rfl
  have hBridge22 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogH0) = N3.frac (-117837239926599950710222276887929660509631198227074041343011555738023776269279433858713915949876957163097113989293891126112196978438540) (15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-117837239926599950710222276887929660509631198227074041343011555738023776269279433858713915949876957163097113989293891126112196978438540 : Int) * (15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383 : Int) = (-235674479853199901420444553775859321019262396454148082686023111476047552538558867717427831899753914326194227978587782252224393956877080 : Int) * 1 * 15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogH0)) = N3.frac (-235674479853199901420444553775859321019262396454148082686023111476047552538558867717427831899753914326194227978587782252224393956877080) (15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25438335259427459567560277238599233207743940663603123935890405758336934490311453372874882783096067612866957354938468896225620732500547184840684001074436916330537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16877553335 : Int) * (534212282486535017650136657133523829885035656255798572812951088825730210982231976156515924119105633179462281333535400390625 : Int) * (25438335259427459567560277238599233207743940663603123935890405758336934490311453372874882783096067612866957354938468896225620732500547184840684001074436916330537 : Int) = (9016196289878581179735347800809656655378156206833966815667462980402584156173422914924045817097018216485320279827518644203353271484375 : Int) * 2182145702217 * 11657487047534365273215527921843352533709013149933224799099549759089520316819352085649633390295996452748656159483162921087922101832441291650764500961 := rfl
  have hBridge32 : ((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) = N3.frac (9016196289878581179735347800809656655378156206833966815667462980402584156173422914924045817097018216485320279827518644203353271484375) (25438335259427459567560277238599233207743940663603123935890405758336934490311453372874882783096067612866957354938468896225620732500547184840684001074436916330537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2182145702217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-16877553335 : Int) * (-16877553335 : Int) * (4761759865704124038715089 : Int) = (284851806575769622225 : Int) * 2182145702217 * 2182145702217 := rfl
  have hBridge37 : (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) = N3.frac (284851806575769622225) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G031082P01LogY ^ 2) = (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogY) := pow_two q11EdgeS003G031082P01LogY
  have hBridge39 : (q11EdgeS003G031082P01LogY ^ 2) = N3.frac (284851806575769622225) (4761759865704124038715089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4761759865704124038715089 - (284851806575769622225 : Int) * 1) * (4761759865704124038715089 : Int) = (4761475013897548269092864 : Int) * 1 * 4761759865704124038715089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2)) = N3.frac (4761475013897548269092864) (4761759865704124038715089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25438335259427459567560277238599233207743940663603123935890405758336934490311453372874882783096067612866957354938468896225620732500547184840684001074436916330537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4761759865704124038715089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25436813520415142423330043799141722449427672403650990294846656103190065022061799540694641033209801304789030608241001701722429951083777789101013531161601467482112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4761475013897548269092864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9016196289878581179735347800809656655378156206833966815667462980402584156173422914924045817097018216485320279827518644203353271484375 : Int) * 4761759865704124038715089 * (25436813520415142423330043799141722449427672403650990294846656103190065022061799540694641033209801304789030608241001701722429951083777789101013531161601467482112 : Int) = (9016196289878581179735347800809656655378156206833966815667462980402584156173422914924045817097018216485320279827518644203353271484375 : Int) * 25438335259427459567560277238599233207743940663603123935890405758336934490311453372874882783096067612866957354938468896225620732500547184840684001074436916330537 * (4761475013897548269092864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) / ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2))) = N3.frac (9016196289878581179735347800809656655378156206833966815667462980402584156173422914924045817097018216485320279827518644203353271484375) (25436813520415142423330043799141722449427672403650990294846656103190065022061799540694641033209801304789030608241001701722429951083777789101013531161601467482112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25436813520415142423330043799141722449427672403650990294846656103190065022061799540694641033209801304789030608241001701722429951083777789101013531161601467482112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12718406760207571211665021899570861224713836201825495147423328051595032511030899770347320516604900652394515304120500850861214975541888894550506765580800733741056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9016196289878581179735347800809656655378156206833966815667462980402584156173422914924045817097018216485320279827518644203353271484375 : Int) * (12718406760207571211665021899570861224713836201825495147423328051595032511030899770347320516604900652394515304120500850861214975541888894550506765580800733741056 : Int) = (9016196289878581179735347800809656655378156206833966815667462980402584156173422914924045817097018216485320279827518644203353271484375 : Int) * 1 * 25436813520415142423330043799141722449427672403650990294846656103190065022061799540694641033209801304789030608241001701722429951083777789101013531161601467482112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) / ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2)))) = N3.frac (9016196289878581179735347800809656655378156206833966815667462980402584156173422914924045817097018216485320279827518644203353271484375) (12718406760207571211665021899570861224713836201825495147423328051595032511030899770347320516604900652394515304120500850861214975541888894550506765580800733741056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G031082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G031082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G031082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G031082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((541317037221 : Int) * 1099511627776 - (1082634074441 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G031082P01LogUp - q11EdgeS003G031082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082634074441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1082634074441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1082634074441 : Int) = (1 : Int) * 1099511627776 * (1082634074441 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G031082P01LogUp - q11EdgeS003G031082P01LogDown) / q11EdgeS003G031082P01LogDown) = N3.frac (1) (1082634074441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12718406760207571211665021899570861224713836201825495147423328051595032511030899770347320516604900652394515304120500850861214975541888894550506765580800733741056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-235674479853199901420444553775859321019262396454148082686023111476047552538558867717427831899753914326194227978587782252224393956877080 : Int) * 12718406760207571211665021899570861224713836201825495147423328051595032511030899770347320516604900652394515304120500850861214975541888894550506765580800733741056 - (9016196289878581179735347800809656655378156206833966815667462980402584156173422914924045817097018216485320279827518644203353271484375 : Int) * 15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383) * (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 : Int) = (-15149134987663218212282993398476621058058018830352921931495040845202329956902824610438620124798248749848375240265636598884062635011122938895998417580712271917995 : Int) * 15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383 * 12718406760207571211665021899570861224713836201825495147423328051595032511030899770347320516604900652394515304120500850861214975541888894550506765580800733741056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) / ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2))))) = N3.frac (-15149134987663218212282993398476621058058018830352921931495040845202329956902824610438620124798248749848375240265636598884062635011122938895998417580712271917995) (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G031082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15149134987663218212282993398476621058058018830352921931495040845202329956902824610438620124798248749848375240265636598884062635011122938895998417580712271917995 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312) * (466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000 : Int) = (640140983685689186439462591942795059238657200499885427745711376285047147984648381142899565172847010350610446600730199121892091015097608895086843411308804265615906265004053123929 : Int) * 979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) / ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2))))) + ((q11EdgeS003G031082P01LogK : Rat) * L2.lo)) = N3.frac (640140983685689186439462591942795059238657200499885427745711376285047147984648381142899565172847010350610446600730199121892091015097608895086843411308804265615906265004053123929) (466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12718406760207571211665021899570861224713836201825495147423328051595032511030899770347320516604900652394515304120500850861214975541888894550506765580800733741056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-235674479853199901420444553775859321019262396454148082686023111476047552538558867717427831899753914326194227978587782252224393956877080 : Int) * 12718406760207571211665021899570861224713836201825495147423328051595032511030899770347320516604900652394515304120500850861214975541888894550506765580800733741056 + (9016196289878581179735347800809656655378156206833966815667462980402584156173422914924045817097018216485320279827518644203353271484375 : Int) * 15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383) * (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 : Int) = (-15149134987663218212282992009982392416756517151109360606807915916966274104471934997649321142800288699141246341962580765943257296271799845458127210264308463324245 : Int) * 15235199918444225928965284543014248122426169023970989212247069108341488441754013270992659344839010573976155506915439416576668412403972383 * 12718406760207571211665021899570861224713836201825495147423328051595032511030899770347320516604900652394515304120500850861214975541888894550506765580800733741056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) / ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2))))) = N3.frac (-15149134987663218212282992009982392416756517151109360606807915916966274104471934997649321142800288699141246341962580765943257296271799845458127210264308463324245) (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1082634074441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15149134987663218212282992009982392416756517151109360606807915916966274104471934997649321142800288699141246341962580765943257296271799845458127210264308463324245 : Int) * 1082634074441 + (1 : Int) * 979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312) * (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 : Int) = (-15149134986758649121344636771964646425971148306006284969775909135309703715332058395410868318407117064843332438036259630418225830515647525502361369681780958973013 : Int) * 979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 * 1082634074441 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) / ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2))))) + ((q11EdgeS003G031082P01LogUp - q11EdgeS003G031082P01LogDown) / q11EdgeS003G031082P01LogDown)) = N3.frac (-15149134986758649121344636771964646425971148306006284969775909135309703715332058395410868318407117064843332438036259630418225830515647525502361369681780958973013) (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G031082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15149134986758649121344636771964646425971148306006284969775909135309703715332058395410868318407117064843332438036259630418225830515647525502361369681780958973013 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312) * (466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000 : Int) = (640140983686120518595117971842575304351402144069488656119393905012089228145873680374892948014476940012188877807331595524696748074447638146388734811709148257232040928537952103591 : Int) * 979317320535982983298206686266956314302965387540563126351596259972817503349379282316743679778577350234377678417278565516313553116725444880389020949721656498061312 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) / ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2))))) + ((q11EdgeS003G031082P01LogUp - q11EdgeS003G031082P01LogDown) / q11EdgeS003G031082P01LogDown)) + ((q11EdgeS003G031082P01LogK : Rat) * L2.hi)) = N3.frac (640140983686120518595117971842575304351402144069488656119393905012089228145873680374892948014476940012188877807331595524696748074447638146388734811709148257232040928537952103591) (466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1507238339596 : Int) * 466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000 ≤ (640140983685689186439462591942795059238657200499885427745711376285047147984648381142899565172847010350610446600730199121892091015097608895086843411308804265615906265004053123929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269420633885966257474305402254269427899291303394984796163016616466576759509979334253117545154669024393179684247339727923476816077301635541463026660423528856042873528752646651904 rfl
  have hInt115 : (640140983685689186439462591942795059238657200499885427745711376285047147984648381142899565172847010350610446600730199121892091015097608895086843411308804265615906265004053123929 : Int) * 1099511627776 < ((1507238339596 : Int)+1) * 466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197554254217510735751844484004311883471064964315015779070250337942458686346772719158720833645998428530775126094151287280148649848260958338422180014973226599957126471247353348095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) / ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2))))) + ((q11EdgeS003G031082P01LogK : Rat) * L2.lo))) = N3.frac (1507238339596) 1099511627776 := root129_rdn_cert (1507238339596 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1507238339598 : Int)-1) * 466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000 < (640140983686120518595117971842575304351402144069488656119393905012089228145873680374892948014476940012188877807331595524696748074447638146388734811709148257232040928537952103591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276700466359267021947204564598149664256644619297330581051668409775446590894954306302551545556487272931961989548228167799251452803896222503336220277224294247418209212863784943615 rfl
  have hInt119 : (640140983686120518595117971842575304351402144069488656119393905012089228145873680374892948014476940012188877807331595524696748074447638146388734811709148257232040928537952103591 : Int) * 1099511627776 ≤ (1507238339598 : Int) * 466974888103476993226149886258581311370356267710000575233266954409035445856752053411838378800667452923954810341491015203625465925562593879885206675396755456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190274421744209971278945321660431647113711648412669994181598544633588854961797747109286833244180179991992820793262847404374013121666371376548986398172461208581790787136215056384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) / ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2))))) + ((q11EdgeS003G031082P01LogUp - q11EdgeS003G031082P01LogDown) / q11EdgeS003G031082P01LogDown)) + ((q11EdgeS003G031082P01LogK : Rat) * L2.hi))) = N3.frac (1507238339598) 1099511627776 := root129_rup_cert (1507238339598 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G031082P01LogPositive.lo = N3.frac (376809584899) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G031082P01LogPositive.hi = N3.frac (753619169799) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1507238339596 : Int) * 274877906944 = (376809584899 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) / ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2))))) + ((q11EdgeS003G031082P01LogK : Rat) * L2.lo))) = q11EdgeS003G031082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1507238339598 : Int) * 549755813888 = (753619169799 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G031082P01LogY * q11EdgeS003G031082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P01LogY) * q11EdgeS003G031082P01LogP6) / ((1 : Rat) - (q11EdgeS003G031082P01LogY ^ 2))))) + ((q11EdgeS003G031082P01LogUp - q11EdgeS003G031082P01LogDown) / q11EdgeS003G031082P01LogDown)) + ((q11EdgeS003G031082P01LogK : Rat) * L2.hi))) = q11EdgeS003G031082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G031082P01LogValue : QI := ⟨((376809584899 : Rat) / 274877906944), ((753619169799 : Rat) / 549755813888)⟩
theorem q11EdgeS003G031082P01LogValue_exact : logI q11EdgeS003G031082P01LogArgument = q11EdgeS003G031082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082P01LogArgument q11EdgeS003G031082P01LogK q11EdgeS003G031082P01LogPositive q11EdgeS003G031082P01LogValue q11EdgeS003G031082P01LogK_exact q11EdgeS003G031082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P01LogArgument = N3.frac (1658649060906942424082991595560355211358929) (421126577280607200823844191660186506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (421126577280607200823844191660186506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421126577280607200823844191660186506249999 rfl
  have hInt7 : (0 : Int) * 421126577280607200823844191660186506250000 < (1658649060906942424082991595560355211358929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1658649060906942424082991595560355211358928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P01LogPositive.lo = N3.frac (376809584899) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G031082P01LogPositive.hi = N3.frac (753619169799) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G031082P01LogValue.lo = N3.frac (376809584899) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G031082P01LogValue.hi = N3.frac (753619169799) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (376809584899 : Int) * 274877906944 = (376809584899 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G031082P01LogPositive.lo = q11EdgeS003G031082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (753619169799 : Int) * 549755813888 = (753619169799 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G031082P01LogPositive.hi = q11EdgeS003G031082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082P01AtanMagnitude : Rat := ((1257050314436792330423 : Rat) / 280131340412500000000)
def q11EdgeS003G031082P01AtanReduced : Rat := ((280131340412500000000 : Rat) / 1257050314436792330423)
def q11EdgeS003G031082P01AtanRatio : Rat := ((-136524952786792330423 : Rat) / 5308332598159669321692)
def q11EdgeS003G031082P01AtanDown : Rat := ((-14139164257 : Rat) / 549755813888)
def q11EdgeS003G031082P01AtanUp : Rat := ((-28278328513 : Rat) / 1099511627776)
def q11EdgeS003G031082P01AtanIndex : Nat := 1
theorem q11EdgeS003G031082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082P01AtanArgument = q11EdgeS003G031082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082P01AtanArgument = N3.frac (1257050314436792330423) (280131340412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (280131340412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280131340412499999999 rfl
  have hInt5 : (0 : Int) * 280131340412500000000 ≤ (1257050314436792330423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1257050314436792330423 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082P01AtanMagnitude = N3.frac (1257050314436792330423) (280131340412500000000) := rfl
  have hInt8 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257050314436792330423 : Int) * 280131340412500000000 = (1257050314436792330423 : Int) * 280131340412500000000 := rfl
  have hBridge11 : q11EdgeS003G031082P01AtanArgument = q11EdgeS003G031082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082P01AtanMagnitude = q11EdgeS003G031082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G031082P01AtanMagnitude = N3.frac (1257050314436792330423) (280131340412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (280131340412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280131340412499999999 rfl
  have hInt5 : (1 : Int) * 280131340412500000000 < (1257050314436792330423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 976918974024292330422 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1257050314436792330423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257050314436792330423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 280131340412500000000 * (1257050314436792330423 : Int) = (280131340412500000000 : Int) * 1 * (1257050314436792330423 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082P01AtanMagnitude) = N3.frac (280131340412500000000) (1257050314436792330423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082P01AtanReduced = N3.frac (280131340412500000000) (1257050314436792330423) := rfl
  have hInt14 : (1257050314436792330423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1257050314436792330423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (280131340412500000000 : Int) * 1257050314436792330423 = (280131340412500000000 : Int) * 1257050314436792330423 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082P01AtanMagnitude) = q11EdgeS003G031082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082P01AtanIndex_exact : atIdx q11EdgeS003G031082P01AtanReduced = q11EdgeS003G031082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G031082P01AtanReduced = N3.frac (280131340412500000000) (1257050314436792330423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1257050314436792330423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257050314436792330422 rfl
  have hInt12 : (1 : Int) * 1257050314436792330423 ≤ (280131340412500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 984000408863207669577 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1257050314436792330423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257050314436792330422 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (280131340412500000000 : Int) * 8 < (3 : Int) * 1257050314436792330423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1530100220010376991268 rfl
  have hBridge25 : q11EdgeS003G031082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G031082P01AtanIndex]
theorem q11EdgeS003G031082P01AtanRatio_exact : (q11EdgeS003G031082P01AtanReduced - (q11EdgeS003G031082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082P01AtanReduced * ((q11EdgeS003G031082P01AtanIndex : Rat) / 4)) = q11EdgeS003G031082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G031082P01AtanReduced = N3.frac (280131340412500000000) (1257050314436792330423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G031082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G031082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1257050314436792330423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5028201257747169321692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((280131340412500000000 : Int) * 4 - (1 : Int) * 1257050314436792330423) * (5028201257747169321692 : Int) = (-136524952786792330423 : Int) * 1257050314436792330423 * 4 := rfl
  have hBridge16 : (q11EdgeS003G031082P01AtanReduced - ((q11EdgeS003G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-136524952786792330423) (5028201257747169321692) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1257050314436792330423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1257050314436792330423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (280131340412500000000 : Int) * (1 : Int) * (1257050314436792330423 : Int) = (70032835103125000000 : Int) * 1257050314436792330423 * 4 := rfl
  have hBridge22 : (q11EdgeS003G031082P01AtanReduced * ((q11EdgeS003G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (70032835103125000000) (1257050314436792330423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1257050314436792330423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1257050314436792330423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1257050314436792330423 + (70032835103125000000 : Int) * 1) * (1257050314436792330423 : Int) = (1327083149539917330423 : Int) * 1 * 1257050314436792330423 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082P01AtanReduced * ((q11EdgeS003G031082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1327083149539917330423) (1257050314436792330423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5028201257747169321692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1257050314436792330423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5308332598159669321692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1327083149539917330423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-136524952786792330423 : Int) * 1257050314436792330423 * (5308332598159669321692 : Int) = (-136524952786792330423 : Int) * 5028201257747169321692 * (1327083149539917330423 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P01AtanReduced - ((q11EdgeS003G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P01AtanReduced * ((q11EdgeS003G031082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-136524952786792330423) (5308332598159669321692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082P01AtanRatio = N3.frac (-136524952786792330423) (5308332598159669321692) := rfl
  have hInt35 : (5308332598159669321692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5308332598159669321692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-136524952786792330423 : Int) * 5308332598159669321692 = (-136524952786792330423 : Int) * 5308332598159669321692 := rfl
  have hBridge38 : ((q11EdgeS003G031082P01AtanReduced - ((q11EdgeS003G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P01AtanReduced * ((q11EdgeS003G031082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082P01AtanDown_exact : rdn q11EdgeS003G031082P01AtanRatio = q11EdgeS003G031082P01AtanDown := by
  have hBridge1 : q11EdgeS003G031082P01AtanRatio = N3.frac (-136524952786792330423) (5308332598159669321692) := rfl
  have hInt2 : 0 < (5308332598159669321692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-28278328514 : Int) * 5308332598159669321692 ≤ (-136524952786792330423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1686698207348745696440 rfl
  have hInt4 : (-136524952786792330423 : Int) * 1099511627776 < ((-28278328514 : Int)+1) * 5308332598159669321692 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3621634390810923625251 rfl
  have hBridge5 : (rdn q11EdgeS003G031082P01AtanRatio) = N3.frac (-28278328514) 1099511627776 := root129_rdn_cert (-28278328514 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-28278328514 : Int) * 549755813888 = (-14139164257 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082P01AtanRatio) = q11EdgeS003G031082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082P01AtanUp_exact : rup q11EdgeS003G031082P01AtanRatio = q11EdgeS003G031082P01AtanUp := by
  have hBridge1 : q11EdgeS003G031082P01AtanRatio = N3.frac (-136524952786792330423) (5308332598159669321692) := rfl
  have hInt2 : 0 < (5308332598159669321692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-28278328513 : Int)-1) * 5308332598159669321692 < (-136524952786792330423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1686698207348745696439 rfl
  have hInt4 : (-136524952786792330423 : Int) * 1099511627776 ≤ (-28278328513 : Int) * 5308332598159669321692 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3621634390810923625252 rfl
  have hBridge5 : (rup q11EdgeS003G031082P01AtanRatio) = N3.frac (-28278328513) 1099511627776 := root129_rup_cert (-28278328513 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P01AtanUp = N3.frac (-28278328513) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-28278328513 : Int) * 1099511627776 = (-28278328513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082P01AtanRatio) = q11EdgeS003G031082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082P01AtanH0 : Rat := ((8735863073656564558619582562535196904993684458802020395713430377523515402475638723620274477316508395844283587212341260677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G031082P01AtanH1 : Rat := ((9633149845416665561811376605656937471228856885126668881054441095952250995976170173190089659191867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G031082P01AtanH2 : Rat := ((19122606279479438658505392271527166944442891790065933396352403926460856837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G031082P01AtanH3 : Rat := ((9038391490089166042420954461230790040211896692415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G031082P01AtanH4 : Rat := ((3322746760247252393183543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G031082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P01AtanP1 : Rat := ((199915965886426362049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G031082P01AtanP2 : Rat := ((39966393416302788926682119905424827478401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G031082P01AtanP3 : Rat := ((7989920142817083500701356205270266055923990333487448553603649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G031082P01AtanP4 : Rat := ((1597312602706690911787663648560308045415002114952849429558249037730214552121516801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G031082P01AtanP5 : Rat := ((319328291792669725059072348924384302746959890363846022415132105097940835497964854300943997886262285249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G031082P01AtanP6 : Rat := ((63838823888594164004566899589529553794241772969571571692276685998580722411192721035158164889636204071460523472504186115201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G031082P01AtanH6_exact : hsum (-q11EdgeS003G031082P01AtanDown ^ 2) 6 0 = q11EdgeS003G031082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge8 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (-199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082P01AtanH5_exact : hsum (-q11EdgeS003G031082P01AtanDown ^ 2) 5 1 = q11EdgeS003G031082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge8 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (-199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-199915965886426362049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH6)) = q11EdgeS003G031082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P01AtanDown ^ 2) 5 0 q11EdgeS003G031082P01AtanH6 q11EdgeS003G031082P01AtanH5 q11EdgeS003G031082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cf13e54cf93c8d92 : q11EdgeS003G031082P01AtanH4 = N3.frac (3322746760247252393183543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanH4_exact : hsum (-q11EdgeS003G031082P01AtanDown ^ 2) 4 2 = q11EdgeS003G031082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge8 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (-199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P01AtanH4 = N3.frac (3322746760247252393183543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cf13e54cf93c8d92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-199915965886426362049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-199915965886426362049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH5) = N3.frac (-199915965886426362049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-199915965886426362049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322746760247252393183543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH5)) = N3.frac (3322746760247252393183543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322746760247252393183543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322746760247252393183543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH5)) = q11EdgeS003G031082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P01AtanDown ^ 2) 4 1 q11EdgeS003G031082P01AtanH5 q11EdgeS003G031082P01AtanH4 q11EdgeS003G031082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e6bc5fe763d09d95 : q11EdgeS003G031082P01AtanH3 = N3.frac (9038391490089166042420954461230790040211896692415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanH3_exact : hsum (-q11EdgeS003G031082P01AtanDown ^ 2) 3 3 = q11EdgeS003G031082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge8 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (-199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P01AtanH3 = N3.frac (9038391490089166042420954461230790040211896692415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6bc5fe763d09d95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P01AtanH4 = N3.frac (3322746760247252393183543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cf13e54cf93c8d92
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-199915965886426362049 : Int) * (3322746760247252393183543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-664270127970823423477920171601591987026559607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH4) = N3.frac (-664270127970823423477920171601591987026559607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-664270127970823423477920171601591987026559607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038391490089166042420954461230790040211896692415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH4)) = N3.frac (9038391490089166042420954461230790040211896692415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038391490089166042420954461230790040211896692415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038391490089166042420954461230790040211896692415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH4)) = q11EdgeS003G031082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P01AtanDown ^ 2) 3 2 q11EdgeS003G031082P01AtanH4 q11EdgeS003G031082P01AtanH3 q11EdgeS003G031082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_29fcf2fd1668549a : q11EdgeS003G031082P01AtanH2 = N3.frac (19122606279479438658505392271527166944442891790065933396352403926460856837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanH2_exact : hsum (-q11EdgeS003G031082P01AtanDown ^ 2) 2 4 = q11EdgeS003G031082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge8 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (-199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P01AtanH2 = N3.frac (19122606279479438658505392271527166944442891790065933396352403926460856837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_29fcf2fd1668549a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P01AtanH3 = N3.frac (9038391490089166042420954461230790040211896692415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6bc5fe763d09d95
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-199915965886426362049 : Int) * (9038391490089166042420954461230790040211896692415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1806918764800832052750195740949521950316456158075626911622644382158335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH3) = N3.frac (-1806918764800832052750195740949521950316456158075626911622644382158335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1806918764800832052750195740949521950316456158075626911622644382158335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19122606279479438658505392271527166944442891790065933396352403926460856837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH3)) = N3.frac (19122606279479438658505392271527166944442891790065933396352403926460856837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19122606279479438658505392271527166944442891790065933396352403926460856837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19122606279479438658505392271527166944442891790065933396352403926460856837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH3)) = q11EdgeS003G031082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P01AtanDown ^ 2) 2 3 q11EdgeS003G031082P01AtanH3 q11EdgeS003G031082P01AtanH2 q11EdgeS003G031082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_188bd941767df289 : q11EdgeS003G031082P01AtanH1 = N3.frac (9633149845416665561811376605656937471228856885126668881054441095952250995976170173190089659191867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanH1_exact : hsum (-q11EdgeS003G031082P01AtanDown ^ 2) 1 5 = q11EdgeS003G031082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge8 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (-199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P01AtanH1 = N3.frac (9633149845416665561811376605656937471228856885126668881054441095952250995976170173190089659191867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_188bd941767df289
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P01AtanH2 = N3.frac (19122606279479438658505392271527166944442891790065933396352403926460856837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_29fcf2fd1668549a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-199915965886426362049 : Int) * (19122606279479438658505392271527166944442891790065933396352403926460856837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3822914304627973994287732725221483326313909099635608355063033089404407448204183358821318979013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH2) = N3.frac (-3822914304627973994287732725221483326313909099635608355063033089404407448204183358821318979013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3822914304627973994287732725221483326313909099635608355063033089404407448204183358821318979013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633149845416665561811376605656937471228856885126668881054441095952250995976170173190089659191867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH2)) = N3.frac (9633149845416665561811376605656937471228856885126668881054441095952250995976170173190089659191867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633149845416665561811376605656937471228856885126668881054441095952250995976170173190089659191867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633149845416665561811376605656937471228856885126668881054441095952250995976170173190089659191867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH2)) = q11EdgeS003G031082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P01AtanDown ^ 2) 1 4 q11EdgeS003G031082P01AtanH2 q11EdgeS003G031082P01AtanH1 q11EdgeS003G031082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76cbbc114749d811 : q11EdgeS003G031082P01AtanH0 = N3.frac (8735863073656564558619582562535196904993684458802020395713430377523515402475638723620274477316508395844283587212341260677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanH0_exact : hsum (-q11EdgeS003G031082P01AtanDown ^ 2) 0 6 = q11EdgeS003G031082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge8 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (-199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P01AtanH0 = N3.frac (8735863073656564558619582562535196904993684458802020395713430377523515402475638723620274477316508395844283587212341260677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_76cbbc114749d811
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P01AtanH1 = N3.frac (9633149845416665561811376605656937471228856885126668881054441095952250995976170173190089659191867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_188bd941767df289
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-199915965886426362049 : Int) * (9633149845416665561811376605656937471228856885126668881054441095952250995976170173190089659191867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1925820455875151495417370072650892420798521816397057370783167802015857571582701566953207366770496660994235918098255483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH1) = N3.frac (-1925820455875151495417370072650892420798521816397057370783167802015857571582701566953207366770496660994235918098255483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1925820455875151495417370072650892420798521816397057370783167802015857571582701566953207366770496660994235918098255483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735863073656564558619582562535196904993684458802020395713430377523515402475638723620274477316508395844283587212341260677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH1)) = N3.frac (8735863073656564558619582562535196904993684458802020395713430377523515402475638723620274477316508395844283587212341260677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735863073656564558619582562535196904993684458802020395713430377523515402475638723620274477316508395844283587212341260677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735863073656564558619582562535196904993684458802020395713430377523515402475638723620274477316508395844283587212341260677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P01AtanDown ^ 2)) * q11EdgeS003G031082P01AtanH1)) = q11EdgeS003G031082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P01AtanDown ^ 2) 0 5 q11EdgeS003G031082P01AtanH1 q11EdgeS003G031082P01AtanH0 q11EdgeS003G031082P01AtanH1_exact hBridge33
theorem q11EdgeS003G031082P01AtanP0_exact : (q11EdgeS003G031082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G031082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d82e13d344212238 : q11EdgeS003G031082P01AtanP1 = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanP1_exact : (q11EdgeS003G031082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G031082P01AtanP1 = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d82e13d344212238
  have hBridge2 : q11EdgeS003G031082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge10 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (199915965886426362049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P01AtanP0 * (q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199915965886426362049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (199915965886426362049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P01AtanP0 * (q11EdgeS003G031082P01AtanDown ^ 2)) = q11EdgeS003G031082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01AtanDown ^ 2) 0 q11EdgeS003G031082P01AtanP0 q11EdgeS003G031082P01AtanP1 q11EdgeS003G031082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_38768f1642a42e20 : q11EdgeS003G031082P01AtanP2 = N3.frac (39966393416302788926682119905424827478401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanP2_exact : (q11EdgeS003G031082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G031082P01AtanP2 = N3.frac (39966393416302788926682119905424827478401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_38768f1642a42e20
  have hBridge2 : q11EdgeS003G031082P01AtanP1 = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d82e13d344212238
  have hBridge3 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge10 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199915965886426362049 : Int) * (199915965886426362049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (39966393416302788926682119905424827478401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P01AtanP1 * (q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (39966393416302788926682119905424827478401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39966393416302788926682119905424827478401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (39966393416302788926682119905424827478401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P01AtanP1 * (q11EdgeS003G031082P01AtanDown ^ 2)) = q11EdgeS003G031082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01AtanDown ^ 2) 1 q11EdgeS003G031082P01AtanP1 q11EdgeS003G031082P01AtanP2 q11EdgeS003G031082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4ef580684bdb3723 : q11EdgeS003G031082P01AtanP3 = N3.frac (7989920142817083500701356205270266055923990333487448553603649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanP3_exact : (q11EdgeS003G031082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G031082P01AtanP3 = N3.frac (7989920142817083500701356205270266055923990333487448553603649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4ef580684bdb3723
  have hBridge2 : q11EdgeS003G031082P01AtanP2 = N3.frac (39966393416302788926682119905424827478401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_38768f1642a42e20
  have hBridge3 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge10 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39966393416302788926682119905424827478401 : Int) * (199915965886426362049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7989920142817083500701356205270266055923990333487448553603649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P01AtanP2 * (q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (7989920142817083500701356205270266055923990333487448553603649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7989920142817083500701356205270266055923990333487448553603649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7989920142817083500701356205270266055923990333487448553603649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P01AtanP2 * (q11EdgeS003G031082P01AtanDown ^ 2)) = q11EdgeS003G031082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01AtanDown ^ 2) 2 q11EdgeS003G031082P01AtanP2 q11EdgeS003G031082P01AtanP3 q11EdgeS003G031082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e0bc9ab2aa5f02cd : q11EdgeS003G031082P01AtanP4 = N3.frac (1597312602706690911787663648560308045415002114952849429558249037730214552121516801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanP4_exact : (q11EdgeS003G031082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G031082P01AtanP4 = N3.frac (1597312602706690911787663648560308045415002114952849429558249037730214552121516801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e0bc9ab2aa5f02cd
  have hBridge2 : q11EdgeS003G031082P01AtanP3 = N3.frac (7989920142817083500701356205270266055923990333487448553603649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4ef580684bdb3723
  have hBridge3 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge10 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7989920142817083500701356205270266055923990333487448553603649 : Int) * (199915965886426362049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1597312602706690911787663648560308045415002114952849429558249037730214552121516801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P01AtanP3 * (q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (1597312602706690911787663648560308045415002114952849429558249037730214552121516801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1597312602706690911787663648560308045415002114952849429558249037730214552121516801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1597312602706690911787663648560308045415002114952849429558249037730214552121516801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P01AtanP3 * (q11EdgeS003G031082P01AtanDown ^ 2)) = q11EdgeS003G031082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01AtanDown ^ 2) 3 q11EdgeS003G031082P01AtanP3 q11EdgeS003G031082P01AtanP4 q11EdgeS003G031082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7f0f2632ef4304b5 : q11EdgeS003G031082P01AtanP5 = N3.frac (319328291792669725059072348924384302746959890363846022415132105097940835497964854300943997886262285249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanP5_exact : (q11EdgeS003G031082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G031082P01AtanP5 = N3.frac (319328291792669725059072348924384302746959890363846022415132105097940835497964854300943997886262285249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f0f2632ef4304b5
  have hBridge2 : q11EdgeS003G031082P01AtanP4 = N3.frac (1597312602706690911787663648560308045415002114952849429558249037730214552121516801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e0bc9ab2aa5f02cd
  have hBridge3 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge10 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1597312602706690911787663648560308045415002114952849429558249037730214552121516801 : Int) * (199915965886426362049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (319328291792669725059072348924384302746959890363846022415132105097940835497964854300943997886262285249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P01AtanP4 * (q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (319328291792669725059072348924384302746959890363846022415132105097940835497964854300943997886262285249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (319328291792669725059072348924384302746959890363846022415132105097940835497964854300943997886262285249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (319328291792669725059072348924384302746959890363846022415132105097940835497964854300943997886262285249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P01AtanP4 * (q11EdgeS003G031082P01AtanDown ^ 2)) = q11EdgeS003G031082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01AtanDown ^ 2) 4 q11EdgeS003G031082P01AtanP4 q11EdgeS003G031082P01AtanP5 q11EdgeS003G031082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f980ce051827baa8 : q11EdgeS003G031082P01AtanP6 = N3.frac (63838823888594164004566899589529553794241772969571571692276685998580722411192721035158164889636204071460523472504186115201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanP6_exact : (q11EdgeS003G031082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G031082P01AtanP6 = N3.frac (63838823888594164004566899589529553794241772969571571692276685998580722411192721035158164889636204071460523472504186115201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f980ce051827baa8
  have hBridge2 : q11EdgeS003G031082P01AtanP5 = N3.frac (319328291792669725059072348924384302746959890363846022415132105097940835497964854300943997886262285249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f0f2632ef4304b5
  have hBridge3 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14139164257 : Int) * (-14139164257 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (199915965886426362049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P01AtanDown ^ 2) = (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanDown) := pow_two q11EdgeS003G031082P01AtanDown
  have hBridge10 : (q11EdgeS003G031082P01AtanDown ^ 2) = N3.frac (199915965886426362049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (319328291792669725059072348924384302746959890363846022415132105097940835497964854300943997886262285249 : Int) * (199915965886426362049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (63838823888594164004566899589529553794241772969571571692276685998580722411192721035158164889636204071460523472504186115201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P01AtanP5 * (q11EdgeS003G031082P01AtanDown ^ 2)) = N3.frac (63838823888594164004566899589529553794241772969571571692276685998580722411192721035158164889636204071460523472504186115201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63838823888594164004566899589529553794241772969571571692276685998580722411192721035158164889636204071460523472504186115201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (63838823888594164004566899589529553794241772969571571692276685998580722411192721035158164889636204071460523472504186115201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P01AtanP5 * (q11EdgeS003G031082P01AtanDown ^ 2)) = q11EdgeS003G031082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P01AtanDown ^ 2) 5 q11EdgeS003G031082P01AtanP5 q11EdgeS003G031082P01AtanP6 q11EdgeS003G031082P01AtanP5_exact hBridge19
def q11EdgeS003G031082P01AtanSeries : QI := ⟨((-485302548699195323455435648176893755273321120129075552798152701280867470783189398689697849269132485431217807048419357703152583376509376425984182072944164713 : Rat) / (45045 * 2 ^ 507)), ((-485302548682029898223474399965538444581197069035102463462156967388966596439050854290446062549239640529425923069564829508916411042111514022151226949543329943 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G031082P01AtanShifted : QI := ⟨((394661234160309280850606231612972883324593274576450955663118842450968458166065902384606152750402353436513709528693317419791564658076608794025015942216145225460451814627047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((394661234161946303371597406069962346042509624783468328320109369220481340095974741465061905649172616881883373788977029663873516290590466055098811651979180341437006588193049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G031082P01AtanPositive : QI := ⟨((2432654803247782325775493490886263051531884029260956300328301559328422121108212471988137062575911288328892605947089021899875167237208861997526160513379089207328242402547431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2432654803249419348305484291803987481933805758489799796264808604711460995069510157484357607153090277685194698265772413877774360732913999983612785283268430935248594998700313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G031082P01AtanValue : QI := ⟨((1486024033445 : Rat) / 1099511627776), ((1486024033447 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f07160ab694650f1 : q11EdgeS003G031082P01AtanSeries.lo = N3.frac (-485302548699195323455435648176893755273321120129075552798152701280867470783189398689697849269132485431217807048419357703152583376509376425984182072944164713) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8afdecad501f9e54 : q11EdgeS003G031082P01AtanSeries.hi = N3.frac (-485302548682029898223474399965538444581197069035102463462156967388966596439050854290446062549239640529425923069564829508916411042111514022151226949543329943) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanSeries_exact : atser q11EdgeS003G031082P01AtanRatio = q11EdgeS003G031082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082P01AtanRatio q11EdgeS003G031082P01AtanDown q11EdgeS003G031082P01AtanUp q11EdgeS003G031082P01AtanH0 q11EdgeS003G031082P01AtanP6 q11EdgeS003G031082P01AtanSeries
    q11EdgeS003G031082P01AtanDown_exact q11EdgeS003G031082P01AtanUp_exact q11EdgeS003G031082P01AtanH0_exact q11EdgeS003G031082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P01AtanDown = N3.frac (-14139164257) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G031082P01AtanUp = N3.frac (-28278328513) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P01AtanH0 = N3.frac (8735863073656564558619582562535196904993684458802020395713430377523515402475638723620274477316508395844283587212341260677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_76cbbc114749d811
  have hBridge7 : q11EdgeS003G031082P01AtanP6 = N3.frac (63838823888594164004566899589529553794241772969571571692276685998580722411192721035158164889636204071460523472504186115201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f980ce051827baa8
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14139164257 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14139164256 rfl
  have hBridge11 : q11EdgeS003G031082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-14139164257 : Int) * (8735863073656564558619582562535196904993684458802020395713430377523515402475638723620274477316508395844283587212341260677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-123517802925091055900646983028458123383543728110629915818456330808738505155672520354256886530202932786561901834084477822250558021989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanH0) = N3.frac (-123517802925091055900646983028458123383543728110629915818456330808738505155672520354256886530202932786561901834084477822250558021989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G031082P01AtanDown) = N3.frac (14139164257) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14139164257) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14139164257 : Int) * (63838823888594164004566899589529553794241772969571571692276685998580722411192721035158164889636204071460523472504186115201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (902627616934528353672168291441584238452702008787675115074751521625544903045574977998880365349256566340352507268940710602925663570657 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G031082P01AtanDown) * q11EdgeS003G031082P01AtanP6) = N3.frac (902627616934528353672168291441584238452702008787675115074751521625544903045574977998880365349256566340352507268940710602925663570657) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (902627616934528353672168291441584238452702008787675115074751521625544903045574977998880365349256566340352507268940710602925663570657 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (902627616934528353672168291441584238452702008787675115074751521625544903045574977998880365349256566340352507268940710602925663570657 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G031082P01AtanDown) * q11EdgeS003G031082P01AtanP6) / (13 : Rat)) = N3.frac (902627616934528353672168291441584238452702008787675115074751521625544903045574977998880365349256566340352507268940710602925663570657) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-123517802925091055900646983028458123383543728110629915818456330808738505155672520354256886530202932786561901834084477822250558021989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (902627616934528353672168291441584238452702008787675115074751521625544903045574977998880365349256566340352507268940710602925663570657 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-485302548699195323455435648176893755273321120129075552798152701280867470783189398689697849269132485431217807048419357703152583376509376425984182072944164713 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanH0) - (((-q11EdgeS003G031082P01AtanDown) * q11EdgeS003G031082P01AtanP6) / (13 : Rat))) = N3.frac (-485302548699195323455435648176893755273321120129075552798152701280867470783189398689697849269132485431217807048419357703152583376509376425984182072944164713) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-123517802925091055900646983028458123383543728110629915818456330808738505155672520354256886530202932786561901834084477822250558021989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (902627616934528353672168291441584238452702008787675115074751521625544903045574977998880365349256566340352507268940710602925663570657 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-485302548699195323449180438791537473782372993869385374025675476359968882235721370644832823091026650833685566116549009698413940501135617301505907224399511703 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanH0) + (((-q11EdgeS003G031082P01AtanDown) * q11EdgeS003G031082P01AtanP6) / (13 : Rat))) = N3.frac (-485302548699195323449180438791537473782372993869385374025675476359968882235721370644832823091026650833685566116549009698413940501135617301505907224399511703) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28278328513 : Int) * 549755813888 - (-14139164257 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G031082P01AtanUp - q11EdgeS003G031082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-485302548699195323449180438791537473782372993869385374025675476359968882235721370644832823091026650833685566116549009698413940501135617301505907224399511703 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-485302548682029898223474399965538444581197069035102463462156967388966596439050854290446062549239640529425923069564829508916411042111514022151226949543329943 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanH0) + (((-q11EdgeS003G031082P01AtanDown) * q11EdgeS003G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P01AtanUp - q11EdgeS003G031082P01AtanDown)) = N3.frac (-485302548682029898223474399965538444581197069035102463462156967388966596439050854290446062549239640529425923069564829508916411042111514022151226949543329943) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G031082P01AtanSeries.lo = N3.frac (-485302548699195323455435648176893755273321120129075552798152701280867470783189398689697849269132485431217807048419357703152583376509376425984182072944164713) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f07160ab694650f1
  have hBridge53 : q11EdgeS003G031082P01AtanSeries.hi = N3.frac (-485302548682029898223474399965538444581197069035102463462156967388966596439050854290446062549239640529425923069564829508916411042111514022151226949543329943) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8afdecad501f9e54
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-485302548699195323455435648176893755273321120129075552798152701280867470783189398689697849269132485431217807048419357703152583376509376425984182072944164713 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-485302548699195323455435648176893755273321120129075552798152701280867470783189398689697849269132485431217807048419357703152583376509376425984182072944164713 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanH0) - (((-q11EdgeS003G031082P01AtanDown) * q11EdgeS003G031082P01AtanP6) / (13 : Rat))) = q11EdgeS003G031082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-485302548682029898223474399965538444581197069035102463462156967388966596439050854290446062549239640529425923069564829508916411042111514022151226949543329943 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-485302548682029898223474399965538444581197069035102463462156967388966596439050854290446062549239640529425923069564829508916411042111514022151226949543329943 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G031082P01AtanDown * q11EdgeS003G031082P01AtanH0) + (((-q11EdgeS003G031082P01AtanDown) * q11EdgeS003G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P01AtanUp - q11EdgeS003G031082P01AtanDown)) = q11EdgeS003G031082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ff65994fdf9ebf1d : q11EdgeS003G031082P01AtanShifted.lo = N3.frac (394661234160309280850606231612972883324593274576450955663118842450968458166065902384606152750402353436513709528693317419791564658076608794025015942216145225460451814627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c97f153a1ecf960 : q11EdgeS003G031082P01AtanShifted.hi = N3.frac (394661234161946303371597406069962346042509624783468328320109369220481340095974741465061905649172616881883373788977029663873516290590466055098811651979180341437006588193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanShifted_exact : atanS q11EdgeS003G031082P01AtanReduced = q11EdgeS003G031082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082P01AtanReduced q11EdgeS003G031082P01AtanRatio q11EdgeS003G031082P01AtanIndex q11EdgeS003G031082P01AtanSeries q11EdgeS003G031082P01AtanShifted
    q11EdgeS003G031082P01AtanIndex_exact q11EdgeS003G031082P01AtanRatio_exact q11EdgeS003G031082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082P01AtanSeries.lo = N3.frac (-485302548699195323455435648176893755273321120129075552798152701280867470783189398689697849269132485431217807048419357703152583376509376425984182072944164713) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f07160ab694650f1
  have hBridge9 : q11EdgeS003G031082P01AtanSeries.hi = N3.frac (-485302548682029898223474399965538444581197069035102463462156967388966596439050854290446062549239640529425923069564829508916411042111514022151226949543329943) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8afdecad501f9e54
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-485302548699195323455435648176893755273321120129075552798152701280867470783189398689697849269132485431217807048419357703152583376509376425984182072944164713 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (394661234160309280850606231612972883324593274576450955663118842450968458166065902384606152750402353436513709528693317419791564658076608794025015942216145225460451814627047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G031082P01AtanSeries.lo) = N3.frac (394661234160309280850606231612972883324593274576450955663118842450968458166065902384606152750402353436513709528693317419791564658076608794025015942216145225460451814627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-485302548682029898223474399965538444581197069035102463462156967388966596439050854290446062549239640529425923069564829508916411042111514022151226949543329943 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (394661234161946303371597406069962346042509624783468328320109369220481340095974741465061905649172616881883373788977029663873516290590466055098811651979180341437006588193049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G031082P01AtanSeries.hi) = N3.frac (394661234161946303371597406069962346042509624783468328320109369220481340095974741465061905649172616881883373788977029663873516290590466055098811651979180341437006588193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082P01AtanShifted.lo = N3.frac (394661234160309280850606231612972883324593274576450955663118842450968458166065902384606152750402353436513709528693317419791564658076608794025015942216145225460451814627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff65994fdf9ebf1d
  have hBridge21 : q11EdgeS003G031082P01AtanShifted.hi = N3.frac (394661234161946303371597406069962346042509624783468328320109369220481340095974741465061905649172616881883373788977029663873516290590466055098811651979180341437006588193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c97f153a1ecf960
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (394661234160309280850606231612972883324593274576450955663118842450968458166065902384606152750402353436513709528693317419791564658076608794025015942216145225460451814627047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (394661234160309280850606231612972883324593274576450955663118842450968458166065902384606152750402353436513709528693317419791564658076608794025015942216145225460451814627047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G031082P01AtanSeries.lo) = q11EdgeS003G031082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (394661234161946303371597406069962346042509624783468328320109369220481340095974741465061905649172616881883373788977029663873516290590466055098811651979180341437006588193049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (394661234161946303371597406069962346042509624783468328320109369220481340095974741465061905649172616881883373788977029663873516290590466055098811651979180341437006588193049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G031082P01AtanSeries.hi) = q11EdgeS003G031082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_633576a48c8c5d70 : q11EdgeS003G031082P01AtanPositive.lo = N3.frac (2432654803247782325775493490886263051531884029260956300328301559328422121108212471988137062575911288328892605947089021899875167237208861997526160513379089207328242402547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f0d806cf0c6804c : q11EdgeS003G031082P01AtanPositive.hi = N3.frac (2432654803249419348305484291803987481933805758489799796264808604711460995069510157484357607153090277685194698265772413877774360732913999983612785283268430935248594998700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P01AtanPositive_exact : atanP q11EdgeS003G031082P01AtanMagnitude = q11EdgeS003G031082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082P01AtanMagnitude q11EdgeS003G031082P01AtanReduced q11EdgeS003G031082P01AtanShifted q11EdgeS003G031082P01AtanPositive
    q11EdgeS003G031082P01AtanReduced_exact q11EdgeS003G031082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P01AtanMagnitude = N3.frac (1257050314436792330423) (280131340412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (280131340412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280131340412499999999 rfl
  have hInt7 : (1 : Int) * 280131340412500000000 < (1257050314436792330423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 976918974024292330422 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082P01AtanShifted.lo = N3.frac (394661234160309280850606231612972883324593274576450955663118842450968458166065902384606152750402353436513709528693317419791564658076608794025015942216145225460451814627047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff65994fdf9ebf1d
  have hBridge24 : q11EdgeS003G031082P01AtanShifted.hi = N3.frac (394661234161946303371597406069962346042509624783468328320109369220481340095974741465061905649172616881883373788977029663873516290590466055098811651979180341437006588193049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c97f153a1ecf960
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (394661234161946303371597406069962346042509624783468328320109369220481340095974741465061905649172616881883373788977029663873516290590466055098811651979180341437006588193049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2432654803247782325775493490886263051531884029260956300328301559328422121108212471988137062575911288328892605947089021899875167237208861997526160513379089207328242402547431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P01AtanShifted.hi) = N3.frac (2432654803247782325775493490886263051531884029260956300328301559328422121108212471988137062575911288328892605947089021899875167237208861997526160513379089207328242402547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (394661234160309280850606231612972883324593274576450955663118842450968458166065902384606152750402353436513709528693317419791564658076608794025015942216145225460451814627047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2432654803249419348305484291803987481933805758489799796264808604711460995069510157484357607153090277685194698265772413877774360732913999983612785283268430935248594998700313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P01AtanShifted.lo) = N3.frac (2432654803249419348305484291803987481933805758489799796264808604711460995069510157484357607153090277685194698265772413877774360732913999983612785283268430935248594998700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082P01AtanPositive.lo = N3.frac (2432654803247782325775493490886263051531884029260956300328301559328422121108212471988137062575911288328892605947089021899875167237208861997526160513379089207328242402547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_633576a48c8c5d70
  have hBridge46 : q11EdgeS003G031082P01AtanPositive.hi = N3.frac (2432654803249419348305484291803987481933805758489799796264808604711460995069510157484357607153090277685194698265772413877774360732913999983612785283268430935248594998700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f0d806cf0c6804c
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2432654803247782325775493490886263051531884029260956300328301559328422121108212471988137062575911288328892605947089021899875167237208861997526160513379089207328242402547431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2432654803247782325775493490886263051531884029260956300328301559328422121108212471988137062575911288328892605947089021899875167237208861997526160513379089207328242402547431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P01AtanShifted.hi) = q11EdgeS003G031082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2432654803249419348305484291803987481933805758489799796264808604711460995069510157484357607153090277685194698265772413877774360732913999983612785283268430935248594998700313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2432654803249419348305484291803987481933805758489799796264808604711460995069510157484357607153090277685194698265772413877774360732913999983612785283268430935248594998700313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P01AtanShifted.lo) = q11EdgeS003G031082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082P01AtanValue_exact : atanI q11EdgeS003G031082P01AtanArgument = q11EdgeS003G031082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082P01AtanArgument q11EdgeS003G031082P01AtanMagnitude q11EdgeS003G031082P01AtanPositive q11EdgeS003G031082P01AtanValue
    q11EdgeS003G031082P01AtanMagnitude_exact q11EdgeS003G031082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P01AtanArgument = N3.frac (1257050314436792330423) (280131340412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (280131340412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280131340412499999999 rfl
  have hInt7 : (0 : Int) * 280131340412500000000 ≤ (1257050314436792330423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1257050314436792330423 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P01AtanPositive.lo = N3.frac (2432654803247782325775493490886263051531884029260956300328301559328422121108212471988137062575911288328892605947089021899875167237208861997526160513379089207328242402547431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_633576a48c8c5d70
  have hBridge10 : q11EdgeS003G031082P01AtanPositive.hi = N3.frac (2432654803249419348305484291803987481933805758489799796264808604711460995069510157484357607153090277685194698265772413877774360732913999983612785283268430935248594998700313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f0d806cf0c6804c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1486024033445 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2432654803247782325775493490886263051531884029260956300328301559328422121108212471988137062575911288328892605947089021899875167237208861997526160513379089207328242402547431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 128837088055260276038827608557151461508913690497051510507010887516064627883671796558974208409636011451616090141829360343226043493565236776109892869469351962030907857043456 rfl
  have hInt13 : (2432654803247782325775493490886263051531884029260956300328301559328422121108212471988137062575911288328892605947089021899875167237208861997526160513379089207328242402547431 : Int) * 1099511627776 < ((1486024033445 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1671088204091733260762248195808073194394390032208146895770758395636893707798073385627511403270299935311832282496426784659339768531696085612649671647906648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G031082P01AtanPositive.lo) = N3.frac (1486024033445) 1099511627776 := root129_rdn_cert (1486024033445 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1486024033447 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2432654803249419348305484291803987481933805758489799796264808604711460995069510157484357607153090277685194698265772413877774360732913999983612785283268430935248594998700313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 128837102564438034590894925211309228556039394891156117026619335035625697452683878319728845983992033998370168300575672641008163477099155270101883010920742237953751030693887 rfl
  have hInt17 : (2432654803249419348305484291803987481933805758489799796264808604711460995069510157484357607153090277685194698265772413877774360732913999983612785283268430935248594998700313 : Int) * 1099511627776 ≤ (1486024033447 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1671088189582555502210180879153915427347264327814042289251149948117332638229061303866756765695943912765078204337680472361557648548162167118657681506455257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G031082P01AtanPositive.hi) = N3.frac (1486024033447) 1099511627776 := root129_rup_cert (1486024033447 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082P01AtanValue.lo = N3.frac (1486024033445) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G031082P01AtanValue.hi = N3.frac (1486024033447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1486024033445 : Int) * 1099511627776 = (1486024033445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082P01AtanPositive.lo) = q11EdgeS003G031082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1486024033447 : Int) * 1099511627776 = (1486024033447 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082P01AtanPositive.hi) = q11EdgeS003G031082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082P01 : EV := ⟨⟨((-28542303969 : Rat) / 1099511627776), ((-28542303965 : Rat) / 1099511627776)⟩, ⟨((376809584899 : Rat) / 549755813888), ((753619169799 : Rat) / 1099511627776)⟩, ⟨((1486024033445 : Rat) / 1099511627776), ((1486024033447 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G031082P01AtU_exact : edge q11EdgeS003G031082P01U q11EdgeS003G031082Y = q11EdgeS003G031082P01 := by
  refine q11Edge082_exact q11EdgeS003G031082P01U q11EdgeS003G031082Y q11EdgeS003G031082P01LogArgument q11EdgeS003G031082P01AtanArgument q11EdgeS003G031082P01LogValue q11EdgeS003G031082P01AtanValue q11EdgeS003G031082P01
    q11EdgeS003G031082P01LogArgument_exact q11EdgeS003G031082P01AtanArgument_exact q11EdgeS003G031082P01LogValue_exact q11EdgeS003G031082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P01U = N3.frac (1257050314436792330423) (648942661011438822500) := rfl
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
  have hInt17 : 0 < (648942661011438822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648942661011438822499 rfl
  have hInt18 : (0 : Int) * 648942661011438822500 ≤ (1257050314436792330423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1257050314436792330423 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082P01LogValue.lo = N3.frac (376809584899) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G031082P01LogValue.hi = N3.frac (753619169799) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (376809584899 : Int) * (549755813888 : Int) = (376809584899 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.lo) = N3.frac (376809584899) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (753619169799 : Int) * (1099511627776 : Int) = (753619169799 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.hi) = N3.frac (753619169799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082P01AtanValue.lo = N3.frac (1486024033445) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G031082P01AtanValue.hi = N3.frac (1486024033447) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((376809584899 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172946228989 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.lo) - (1 : Rat)) = N3.frac (-172946228989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (356760000770988035141407866880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1257050314436792330423 : Int) * (-172946228989 : Int) * (356760000770988035141407866880000 : Int) = (-217402111531279938943975109232347 : Int) * 648942661011438822500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.lo) - (1 : Rat))) = N3.frac (-217402111531279938943975109232347) (356760000770988035141407866880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (1486024033445 : Int) * (4459500009637350439267598336 : Int) = (2601761902338359875600390625 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082P01AtanValue.lo) = N3.frac (2601761902338359875600390625) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (356760000770988035141407866880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (356760000770988035141407866880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-217402111531279938943975109232347 : Int) * 4459500009637350439267598336 + (2601761902338359875600390625 : Int) * 356760000770988035141407866880000) * (356760000770988035141407866880000 : Int) = (-9261159344211148895943859232347 : Int) * 356760000770988035141407866880000 * 4459500009637350439267598336 := rfl
  have hBridge57 : ((q11EdgeS003G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P01AtanValue.lo)) = N3.frac (-9261159344211148895943859232347) (356760000770988035141407866880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((753619169799 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345892457977 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.hi) - (1 : Rat)) = N3.frac (-345892457977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1257050314436792330423 : Int) * (-345892457977 : Int) * (713520001541976070282815733760000 : Int) = (-434804223061302827573513426134271 : Int) * 648942661011438822500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.hi) - (1 : Rat))) = N3.frac (-434804223061302827573513426134271) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (1486024033447 : Int) * (4459500009637350439267598336 : Int) = (2601761902341861517355546875 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082P01AtanValue.hi) = N3.frac (2601761902341861517355546875) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (713520001541976070282815733760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-434804223061302827573513426134271 : Int) * 4459500009637350439267598336 + (2601761902341861517355546875 : Int) * 713520001541976070282815733760000) * (713520001541976070282815733760000 : Int) = (-18522318686604984796625926134271 : Int) * 713520001541976070282815733760000 * 4459500009637350439267598336 := rfl
  have hBridge77 : ((q11EdgeS003G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P01AtanValue.hi)) = N3.frac (-18522318686604984796625926134271) (713520001541976070282815733760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (356760000770988035141407866880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-28542303969 : Int) * 356760000770988035141407866880000 ≤ (-9261159344211148895943859232347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339701850241779326627591883849728 rfl
  have hInt80 : (-9261159344211148895943859232347 : Int) * 1099511627776 < ((-28542303969 : Int)+1) * 356760000770988035141407866880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17058150529208708513815983030271 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P01AtanValue.lo))) = N3.frac (-28542303969) 1099511627776 := root129_rdn_cert (-28542303969 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (713520001541976070282815733760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-28542303965 : Int)-1) * 713520001541976070282815733760000 < (-18522318686604984796625926134271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537000465456401902889401743048703 rfl
  have hInt84 : (-18522318686604984796625926134271 : Int) * 1099511627776 ≤ (-28542303965 : Int) * 713520001541976070282815733760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176519536085574167393413990711296 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P01AtanValue.hi))) = N3.frac (-28542303965) 1099511627776 := root129_rup_cert (-28542303965 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082P01.g.lo = N3.frac (-28542303969) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-28542303969 : Int) * 1099511627776 = (-28542303969 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P01AtanValue.lo))) = q11EdgeS003G031082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082P01.g.hi = N3.frac (-28542303965) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-28542303965 : Int) * 1099511627776 = (-28542303965 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P01AtanValue.hi))) = q11EdgeS003G031082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082P01.l.lo = N3.frac (376809584899) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (376809584899 : Int) * 549755813888 = (376809584899 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.lo) = q11EdgeS003G031082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082P01.l.hi = N3.frac (753619169799) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (753619169799 : Int) * 1099511627776 = (753619169799 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P01LogValue.hi) = q11EdgeS003G031082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082P01.a.lo = N3.frac (1486024033445) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1486024033445 : Int) * 1099511627776 = (1486024033445 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G031082P01AtanValue.lo = q11EdgeS003G031082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082P01.a.hi = N3.frac (1486024033447) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1486024033447 : Int) * 1099511627776 = (1486024033447 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G031082P01AtanValue.hi = q11EdgeS003G031082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082P01_exact : edge (q11EdgeS003G031082X - pinnedEdge 1) q11EdgeS003G031082Y = q11EdgeS003G031082P01 := by
  rw [q11EdgeS003G031082P01U_exact]
  exact q11EdgeS003G031082P01AtU_exact

end Li2Lean.P0.Q11Data
end
