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
def q11EdgeS003G031082P05U : Rat := ((932578983931072919173 : Rat) / 648942661011438822500)
def q11EdgeS003G031082P05LogArgument : Rat := ((948177129151216317659448112935331791003929 : Rat) / 421126577280607200823844191660186506250000)
def q11EdgeS003G031082P05AtanArgument : Rat := ((932578983931072919173 : Rat) / 280131340412500000000)
theorem q11EdgeS003G031082P05U_exact : q11EdgeS003G031082X - pinnedEdge 5 = q11EdgeS003G031082P05U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 32 - (28 : Int) * 1297885322022877645000) * (648942661011438822500 : Int) = (932578983931072919173 : Int) * 1297885322022877645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G031082X - pinnedEdge 5) = N3.frac (932578983931072919173) (648942661011438822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082P05U = N3.frac (932578983931072919173) (648942661011438822500) := rfl
  have hInt9 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (932578983931072919173 : Int) * 648942661011438822500 = (932578983931072919173 : Int) * 648942661011438822500 := rfl
  have hBridge12 : (q11EdgeS003G031082X - pinnedEdge 5) = q11EdgeS003G031082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082P05LogArgument_exact : q11EdgeS003G031082P05U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082P05LogArgument := by
  have hBridge1 : q11EdgeS003G031082P05U = N3.frac (932578983931072919173) (648942661011438822500) := rfl
  have hInt2 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (932578983931072919173 : Int) * (932578983931072919173 : Int) * (421126577280607200823844191660186506250000 : Int) = (869703561269912361989291862935331791003929 : Int) * 648942661011438822500 * 648942661011438822500 := rfl
  have hBridge6 : (q11EdgeS003G031082P05U * q11EdgeS003G031082P05U) = N3.frac (869703561269912361989291862935331791003929) (421126577280607200823844191660186506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05U ^ 2) = (q11EdgeS003G031082P05U * q11EdgeS003G031082P05U) := pow_two q11EdgeS003G031082P05U
  have hBridge8 : (q11EdgeS003G031082P05U ^ 2) = N3.frac (869703561269912361989291862935331791003929) (421126577280607200823844191660186506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((869703561269912361989291862935331791003929 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 421126577280607200823844191660186506250000) * (421126577280607200823844191660186506250000 : Int) = (948177129151216317659448112935331791003929 : Int) * 421126577280607200823844191660186506250000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082P05U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (948177129151216317659448112935331791003929) (421126577280607200823844191660186506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082P05LogArgument = N3.frac (948177129151216317659448112935331791003929) (421126577280607200823844191660186506250000) := rfl
  have hInt23 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (948177129151216317659448112935331791003929 : Int) * 421126577280607200823844191660186506250000 = (948177129151216317659448112935331791003929 : Int) * 421126577280607200823844191660186506250000 := rfl
  have hBridge26 : ((q11EdgeS003G031082P05U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082P05AtanArgument_exact : q11EdgeS003G031082P05U / q11EdgeS003G031082Y = q11EdgeS003G031082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G031082P05U = N3.frac (932578983931072919173) (648942661011438822500) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (932578983931072919173 : Int) * 259577064404575529 * (280131340412500000000 : Int) = (932578983931072919173 : Int) * 648942661011438822500 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082P05U / q11EdgeS003G031082Y) = N3.frac (932578983931072919173) (280131340412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082P05AtanArgument = N3.frac (932578983931072919173) (280131340412500000000) := rfl
  have hInt10 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (932578983931072919173 : Int) * 280131340412500000000 = (932578983931072919173 : Int) * 280131340412500000000 := rfl
  have hBridge13 : (q11EdgeS003G031082P05U / q11EdgeS003G031082Y) = q11EdgeS003G031082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082P05LogK : Int := 1
def q11EdgeS003G031082P05LogDown : Rat := ((618894552693 : Rat) / 549755813888)
def q11EdgeS003G031082P05LogUp : Rat := ((1237789105387 : Rat) / 1099511627776)
def q11EdgeS003G031082P05LogY : Rat := ((69138738805 : Rat) / 1168650366581)
theorem q11EdgeS003G031082P05LogK_exact : logRed q11EdgeS003G031082P05LogArgument = q11EdgeS003G031082P05LogK := by
  have hBridge1 : q11EdgeS003G031082P05LogArgument = N3.frac (948177129151216317659448112935331791003929) (421126577280607200823844191660186506250000) := rfl
  have hInt2 : (421126577280607200823844191660186506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (125033378311565055998776946742153879534169 : Int) * 948177129151216317659448112935331791003929 + (-281515810427092436378903121411294297717739 : Int) * 421126577280607200823844191660186506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082P05LogArgument.num = (948177129151216317659448112935331791003929 : Int) ∧ q11EdgeS003G031082P05LogArgument.den = (421126577280607200823844191660186506250000 : Nat) := N3.canonical hInt2 (125033378311565055998776946742153879534169) (-281515810427092436378903121411294297717739) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 948177129151216317659448112935331791003929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (948177129151216317659448112935331791003929 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 948177129151216317659448112935331791003929 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 421126577280607200823844191660186506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (421126577280607200823844191660186506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 421126577280607200823844191660186506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (842253154561214401647688383320373012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (948177129151216317659448112935331791003929 : Int) * 1 * (842253154561214401647688383320373012500000 : Int) = (948177129151216317659448112935331791003929 : Int) * 421126577280607200823844191660186506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082P05LogArgument / pow2z (1 : Int)) = N3.frac (948177129151216317659448112935331791003929) (842253154561214401647688383320373012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (842253154561214401647688383320373012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 842253154561214401647688383320373012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (948177129151216317659448112935331791003929 : Int) * 3 ≤ (4 : Int) * 842253154561214401647688383320373012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524481230791208653612409194475496676988213 rfl
  have hBridge42 : (q11EdgeS003G031082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (842253154561214401647688383320373012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 842253154561214401647688383320373012499999 rfl
  have hInt45 : (2 : Int) * 842253154561214401647688383320373012500000 ≤ (948177129151216317659448112935331791003929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1160025078331220149682967572165249348011787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G031082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G031082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 948177129151216317659448112935331791003929 : Int) - (Nat.log2 421126577280607200823844191660186506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G031082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G031082P05LogDown_exact : rdn (q11EdgeS003G031082P05LogArgument / pow2z q11EdgeS003G031082P05LogK) = q11EdgeS003G031082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P05LogArgument = N3.frac (948177129151216317659448112935331791003929) (421126577280607200823844191660186506250000) := rfl
  have hInt10 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (842253154561214401647688383320373012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (948177129151216317659448112935331791003929 : Int) * 1 * (842253154561214401647688383320373012500000 : Int) = (948177129151216317659448112935331791003929 : Int) * 421126577280607200823844191660186506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P05LogArgument / pow2z q11EdgeS003G031082P05LogK) = N3.frac (948177129151216317659448112935331791003929) (842253154561214401647688383320373012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (842253154561214401647688383320373012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1237789105386 : Int) * 842253154561214401647688383320373012500000 ≤ (948177129151216317659448112935331791003929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166475090801000734308983579178612676531904 rfl
  have hInt18 : (948177129151216317659448112935331791003929 : Int) * 1099511627776 < ((1237789105386 : Int)+1) * 842253154561214401647688383320373012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675778063760213667338704804141760335968095 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082P05LogArgument / pow2z q11EdgeS003G031082P05LogK)) = N3.frac (1237789105386) 1099511627776 := root129_rdn_cert (1237789105386 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P05LogDown = N3.frac (618894552693) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1237789105386 : Int) * 549755813888 = (618894552693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082P05LogArgument / pow2z q11EdgeS003G031082P05LogK)) = q11EdgeS003G031082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P05LogUp_exact : rup (q11EdgeS003G031082P05LogArgument / pow2z q11EdgeS003G031082P05LogK) = q11EdgeS003G031082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P05LogArgument = N3.frac (948177129151216317659448112935331791003929) (421126577280607200823844191660186506250000) := rfl
  have hInt10 : (421126577280607200823844191660186506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (842253154561214401647688383320373012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (948177129151216317659448112935331791003929 : Int) * 1 * (842253154561214401647688383320373012500000 : Int) = (948177129151216317659448112935331791003929 : Int) * 421126577280607200823844191660186506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P05LogArgument / pow2z q11EdgeS003G031082P05LogK) = N3.frac (948177129151216317659448112935331791003929) (842253154561214401647688383320373012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (842253154561214401647688383320373012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1237789105387 : Int)-1) * 842253154561214401647688383320373012500000 < (948177129151216317659448112935331791003929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166475090801000734308983579178612676531903 rfl
  have hInt18 : (948177129151216317659448112935331791003929 : Int) * 1099511627776 ≤ (1237789105387 : Int) * 842253154561214401647688383320373012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 675778063760213667338704804141760335968096 rfl
  have hBridge19 : (rup (q11EdgeS003G031082P05LogArgument / pow2z q11EdgeS003G031082P05LogK)) = N3.frac (1237789105387) 1099511627776 := root129_rup_cert (1237789105387 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P05LogUp = N3.frac (1237789105387) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1237789105387 : Int) * 1099511627776 = (1237789105387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082P05LogArgument / pow2z q11EdgeS003G031082P05LogK)) = q11EdgeS003G031082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P05LogY_exact : logCoordinate q11EdgeS003G031082P05LogDown = q11EdgeS003G031082P05LogY := by
  have hBridge1 : q11EdgeS003G031082P05LogDown = N3.frac (618894552693) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((618894552693 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (69138738805 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082P05LogDown - (1 : Rat)) = N3.frac (69138738805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((618894552693 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1168650366581 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082P05LogDown + (1 : Rat)) = N3.frac (1168650366581) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69138738805 : Int) * 549755813888 * (1168650366581 : Int) = (69138738805 : Int) * 549755813888 * (1168650366581 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082P05LogDown - (1 : Rat)) / (q11EdgeS003G031082P05LogDown + (1 : Rat))) = N3.frac (69138738805) (1168650366581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082P05LogDown = ((q11EdgeS003G031082P05LogDown - (1 : Rat)) / (q11EdgeS003G031082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082P05LogDown = N3.frac (69138738805) (1168650366581) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt23 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69138738805 : Int) * 1168650366581 = (69138738805 : Int) * 1168650366581 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082P05LogDown = q11EdgeS003G031082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082P05LogH0 : Rat := ((3296755083905133238013342775210834613092514604473967901626421114551304923859626792441950059572613016248639070005728415139868 : Rat) / 3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093)
def q11EdgeS003G031082P05LogH1 : Rat := ((805382395814598553982965395438969220616483499675834629179488388287028826725734054467813147198123111 : Rat) / 2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813)
def q11EdgeS003G031082P05LogH2 : Rat := ((1769816275332554200928188825959670414226311407158162584783725861771903258208 : Rat) / 8826953459365352131719840681089328494850295949773113030540294317533661191665)
def q11EdgeS003G031082P05LogH3 : Rat := ((185164456500407010786869372103930573056330468479679 : Rat) / 1292622267719446235399215247772611729832021333535653)
def q11EdgeS003G031082P05LogH4 : Rat := ((15066201959240876613377396 : Rat) / 135208624251680662481326539)
def q11EdgeS003G031082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P05LogP1 : Rat := ((4780165203546012828025 : Rat) / 1365743679309905681629561)
def q11EdgeS003G031082P05LogP2 : Rat := ((22849979373192094251131586436517858225400625 : Rat) / 1865255797574958492639560242096120822268429052721)
def q11EdgeS003G031082P05LogP3 : Rat := ((109226676301476981831825085111662136443755246262518878144852515625 : Rat) / 2547461315834156459370805391367771571385366796471316891930820870861085481)
def q11EdgeS003G031082P05LogP4 : Rat := ((522121557355304172481094164167717073790031960860756762801349432973460084527941750390625 : Rat) / 3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841)
def q11EdgeS003G031082P05LogP5 : Rat := ((2495827300491078780879223369871375217503632927432620361794653274242323643753974961950734304685128804697265625 : Rat) / 4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801)
def q11EdgeS003G031082P05LogP6 : Rat := ((11930466815867633322893660694754480448616562808803494075979066859362868970330296427923579619864014792213361275687188782890869140625 : Rat) / 6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361)
theorem q11EdgeS003G031082P05LogH6_exact : hsum (q11EdgeS003G031082P05LogY ^ 2) 6 0 = q11EdgeS003G031082P05LogH6 := by
  have hBridge1 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt2 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge6 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge8 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082P05LogH5_exact : hsum (q11EdgeS003G031082P05LogY ^ 2) 5 1 = q11EdgeS003G031082P05LogH5 := by
  have hBridge1 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt2 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge6 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge8 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4780165203546012828025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1365743679309905681629561 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH6)) = q11EdgeS003G031082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 5 0 q11EdgeS003G031082P05LogH6 q11EdgeS003G031082P05LogH5 q11EdgeS003G031082P05LogH6_exact hBridge32
theorem q11EdgeS003G031082P05LogH4_exact : hsum (q11EdgeS003G031082P05LogY ^ 2) 4 2 = q11EdgeS003G031082P05LogH4 := by
  have hBridge1 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt2 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge6 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge8 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P05LogH4 = N3.frac (15066201959240876613377396) (135208624251680662481326539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15023180472408962497925171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4780165203546012828025 : Int) * (1 : Int) * (15023180472408962497925171 : Int) = (4780165203546012828025 : Int) * 1365743679309905681629561 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH5) = N3.frac (4780165203546012828025) (15023180472408962497925171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15023180472408962497925171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135208624251680662481326539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15023180472408962497925171 + (4780165203546012828025 : Int) * 9) * (135208624251680662481326539 : Int) = (15066201959240876613377396 : Int) * 9 * 15023180472408962497925171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH5)) = N3.frac (15066201959240876613377396) (135208624251680662481326539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135208624251680662481326539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135208624251680662481326539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15066201959240876613377396 : Int) * 135208624251680662481326539 = (15066201959240876613377396 : Int) * 135208624251680662481326539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH5)) = q11EdgeS003G031082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 4 1 q11EdgeS003G031082P05LogH5 q11EdgeS003G031082P05LogH4 q11EdgeS003G031082P05LogH5_exact hBridge32
theorem q11EdgeS003G031082P05LogH3_exact : hsum (q11EdgeS003G031082P05LogY ^ 2) 3 3 = q11EdgeS003G031082P05LogH3 := by
  have hBridge1 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt2 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge6 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge8 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P05LogH3 = N3.frac (185164456500407010786869372103930573056330468479679) (1292622267719446235399215247772611729832021333535653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P05LogH4 = N3.frac (15066201959240876613377396) (135208624251680662481326539) := rfl
  have hInt19 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (135208624251680662481326539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (184660323959920890771316463967515961404574476219379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4780165203546012828025 : Int) * (15066201959240876613377396 : Int) * (184660323959920890771316463967515961404574476219379 : Int) = (72018934355160002221844019487801664536570322900 : Int) * 1365743679309905681629561 * 135208624251680662481326539 := rfl
  have hBridge23 : ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH4) = N3.frac (72018934355160002221844019487801664536570322900) (184660323959920890771316463967515961404574476219379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184660323959920890771316463967515961404574476219379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1292622267719446235399215247772611729832021333535653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 184660323959920890771316463967515961404574476219379 + (72018934355160002221844019487801664536570322900 : Int) * 7) * (1292622267719446235399215247772611729832021333535653 : Int) = (185164456500407010786869372103930573056330468479679 : Int) * 7 * 184660323959920890771316463967515961404574476219379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH4)) = N3.frac (185164456500407010786869372103930573056330468479679) (1292622267719446235399215247772611729832021333535653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1292622267719446235399215247772611729832021333535653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1292622267719446235399215247772611729832021333535653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185164456500407010786869372103930573056330468479679 : Int) * 1292622267719446235399215247772611729832021333535653 = (185164456500407010786869372103930573056330468479679 : Int) * 1292622267719446235399215247772611729832021333535653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH4)) = q11EdgeS003G031082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 3 2 q11EdgeS003G031082P05LogH4 q11EdgeS003G031082P05LogH3 q11EdgeS003G031082P05LogH4_exact hBridge32
theorem q11EdgeS003G031082P05LogH2_exact : hsum (q11EdgeS003G031082P05LogY ^ 2) 2 4 = q11EdgeS003G031082P05LogH2 := by
  have hBridge1 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt2 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge6 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge8 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P05LogH2 = N3.frac (1769816275332554200928188825959670414226311407158162584783725861771903258208) (8826953459365352131719840681089328494850295949773113030540294317533661191665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P05LogH3 = N3.frac (185164456500407010786869372103930573056330468479679) (1292622267719446235399215247772611729832021333535653) := rfl
  have hInt19 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1292622267719446235399215247772611729832021333535653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1765390691873070426343968136217865698970059189954622606108058863506732238333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4780165203546012828025 : Int) * (185164456500407010786869372103930573056330468479679 : Int) * (1765390691873070426343968136217865698970059189954622606108058863506732238333 : Int) = (885116691896754916844137948360943051250443440707995735133399653034203975 : Int) * 1365743679309905681629561 * 1292622267719446235399215247772611729832021333535653 := rfl
  have hBridge23 : ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH3) = N3.frac (885116691896754916844137948360943051250443440707995735133399653034203975) (1765390691873070426343968136217865698970059189954622606108058863506732238333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1765390691873070426343968136217865698970059189954622606108058863506732238333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8826953459365352131719840681089328494850295949773113030540294317533661191665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1765390691873070426343968136217865698970059189954622606108058863506732238333 + (885116691896754916844137948360943051250443440707995735133399653034203975 : Int) * 5) * (8826953459365352131719840681089328494850295949773113030540294317533661191665 : Int) = (1769816275332554200928188825959670414226311407158162584783725861771903258208 : Int) * 5 * 1765390691873070426343968136217865698970059189954622606108058863506732238333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH3)) = N3.frac (1769816275332554200928188825959670414226311407158162584783725861771903258208) (8826953459365352131719840681089328494850295949773113030540294317533661191665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8826953459365352131719840681089328494850295949773113030540294317533661191665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8826953459365352131719840681089328494850295949773113030540294317533661191665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1769816275332554200928188825959670414226311407158162584783725861771903258208 : Int) * 8826953459365352131719840681089328494850295949773113030540294317533661191665 = (1769816275332554200928188825959670414226311407158162584783725861771903258208 : Int) * 8826953459365352131719840681089328494850295949773113030540294317533661191665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH3)) = q11EdgeS003G031082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 2 3 q11EdgeS003G031082P05LogH3 q11EdgeS003G031082P05LogH2 q11EdgeS003G031082P05LogH3_exact hBridge32
theorem q11EdgeS003G031082P05LogH1_exact : hsum (q11EdgeS003G031082P05LogY ^ 2) 1 5 = q11EdgeS003G031082P05LogH1 := by
  have hBridge1 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt2 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge6 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge8 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P05LogH1 = N3.frac (805382395814598553982965395438969220616483499675834629179488388287028826725734054467813147198123111) (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P05LogH2 = N3.frac (1769816275332554200928188825959670414226311407158162584783725861771903258208) (8826953459365352131719840681089328494850295949773113030540294317533661191665) := rfl
  have hInt19 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8826953459365352131719840681089328494850295949773113030540294317533661191665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4780165203546012828025 : Int) * (1769816275332554200928188825959670414226311407158162584783725861771903258208 : Int) * (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 : Int) = (1692002835202817046793479698852246811247330826601609077797289845302749173750122574344972374735840 : Int) * 1365743679309905681629561 * 8826953459365352131719840681089328494850295949773113030540294317533661191665 := rfl
  have hBridge23 : ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH2) = N3.frac (1692002835202817046793479698852246811247330826601609077797289845302749173750122574344972374735840) (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 + (1692002835202817046793479698852246811247330826601609077797289845302749173750122574344972374735840 : Int) * 3) * (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 : Int) = (805382395814598553982965395438969220616483499675834629179488388287028826725734054467813147198123111 : Int) * 3 * 2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH2)) = N3.frac (805382395814598553982965395438969220616483499675834629179488388287028826725734054467813147198123111) (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (805382395814598553982965395438969220616483499675834629179488388287028826725734054467813147198123111 : Int) * 2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 = (805382395814598553982965395438969220616483499675834629179488388287028826725734054467813147198123111 : Int) * 2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH2)) = q11EdgeS003G031082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 1 4 q11EdgeS003G031082P05LogH2 q11EdgeS003G031082P05LogH1 q11EdgeS003G031082P05LogH2_exact hBridge32
theorem q11EdgeS003G031082P05LogH0_exact : hsum (q11EdgeS003G031082P05LogY ^ 2) 0 6 = q11EdgeS003G031082P05LogH0 := by
  have hBridge1 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt2 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge6 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge8 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P05LogH0 = N3.frac (3296755083905133238013342775210834613092514604473967901626421114551304923859626792441950059572613016248639070005728415139868) (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P05LogH1 = N3.frac (805382395814598553982965395438969220616483499675834629179488388287028826725734054467813147198123111) (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813) := rfl
  have hInt19 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4780165203546012828025 : Int) * (805382395814598553982965395438969220616483499675834629179488388287028826725734054467813147198123111 : Int) * (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 : Int) = (3849860904021465966743767118070810141818288653813822763974950471662727613983520246904362841866405084951229337809220985775 : Int) * 1365743679309905681629561 * 2411071178938187210808515747220350921415708506547699060305073295325178232655951795680404524470161813 := rfl
  have hBridge23 : ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH1) = N3.frac (3849860904021465966743767118070810141818288653813822763974950471662727613983520246904362841866405084951229337809220985775) (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 + (3849860904021465966743767118070810141818288653813822763974950471662727613983520246904362841866405084951229337809220985775 : Int) * 1) * (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 : Int) = (3296755083905133238013342775210834613092514604473967901626421114551304923859626792441950059572613016248639070005728415139868 : Int) * 1 * 3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH1)) = N3.frac (3296755083905133238013342775210834613092514604473967901626421114551304923859626792441950059572613016248639070005728415139868) (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3296755083905133238013342775210834613092514604473967901626421114551304923859626792441950059572613016248639070005728415139868 : Int) * 3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 = (3296755083905133238013342775210834613092514604473967901626421114551304923859626792441950059572613016248639070005728415139868 : Int) * 3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P05LogY ^ 2) * q11EdgeS003G031082P05LogH1)) = q11EdgeS003G031082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 0 5 q11EdgeS003G031082P05LogH1 q11EdgeS003G031082P05LogH0 q11EdgeS003G031082P05LogH1_exact hBridge32
theorem q11EdgeS003G031082P05LogP0_exact : (q11EdgeS003G031082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P05LogP0 := by
  have hBridge1 : q11EdgeS003G031082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082P05LogP1_exact : (q11EdgeS003G031082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P05LogP1 := by
  have hBridge1 : q11EdgeS003G031082P05LogP1 = N3.frac (4780165203546012828025) (1365743679309905681629561) := rfl
  have hBridge2 : q11EdgeS003G031082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt4 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge8 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge10 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4780165203546012828025 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1 * 1365743679309905681629561 := rfl
  have hBridge15 : (q11EdgeS003G031082P05LogP0 * (q11EdgeS003G031082P05LogY ^ 2)) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4780165203546012828025 : Int) * 1365743679309905681629561 = (4780165203546012828025 : Int) * 1365743679309905681629561 := rfl
  have hBridge19 : (q11EdgeS003G031082P05LogP0 * (q11EdgeS003G031082P05LogY ^ 2)) = q11EdgeS003G031082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 0 q11EdgeS003G031082P05LogP0 q11EdgeS003G031082P05LogP1 q11EdgeS003G031082P05LogP0_exact hBridge19
theorem q11EdgeS003G031082P05LogP2_exact : (q11EdgeS003G031082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P05LogP2 := by
  have hBridge1 : q11EdgeS003G031082P05LogP2 = N3.frac (22849979373192094251131586436517858225400625) (1865255797574958492639560242096120822268429052721) := rfl
  have hBridge2 : q11EdgeS003G031082P05LogP1 = N3.frac (4780165203546012828025) (1365743679309905681629561) := rfl
  have hBridge3 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt4 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge8 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge10 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge9.trans hBridge8
  have hInt11 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1865255797574958492639560242096120822268429052721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4780165203546012828025 : Int) * (4780165203546012828025 : Int) * (1865255797574958492639560242096120822268429052721 : Int) = (22849979373192094251131586436517858225400625 : Int) * 1365743679309905681629561 * 1365743679309905681629561 := rfl
  have hBridge15 : (q11EdgeS003G031082P05LogP1 * (q11EdgeS003G031082P05LogY ^ 2)) = N3.frac (22849979373192094251131586436517858225400625) (1865255797574958492639560242096120822268429052721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1865255797574958492639560242096120822268429052721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1865255797574958492639560242096120822268429052721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22849979373192094251131586436517858225400625 : Int) * 1865255797574958492639560242096120822268429052721 = (22849979373192094251131586436517858225400625 : Int) * 1865255797574958492639560242096120822268429052721 := rfl
  have hBridge19 : (q11EdgeS003G031082P05LogP1 * (q11EdgeS003G031082P05LogY ^ 2)) = q11EdgeS003G031082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 1 q11EdgeS003G031082P05LogP1 q11EdgeS003G031082P05LogP2 q11EdgeS003G031082P05LogP1_exact hBridge19
theorem q11EdgeS003G031082P05LogP3_exact : (q11EdgeS003G031082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P05LogP3 := by
  have hBridge1 : q11EdgeS003G031082P05LogP3 = N3.frac (109226676301476981831825085111662136443755246262518878144852515625) (2547461315834156459370805391367771571385366796471316891930820870861085481) := rfl
  have hBridge2 : q11EdgeS003G031082P05LogP2 = N3.frac (22849979373192094251131586436517858225400625) (1865255797574958492639560242096120822268429052721) := rfl
  have hBridge3 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt4 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge8 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge10 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge9.trans hBridge8
  have hInt11 : (1865255797574958492639560242096120822268429052721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2547461315834156459370805391367771571385366796471316891930820870861085481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22849979373192094251131586436517858225400625 : Int) * (4780165203546012828025 : Int) * (2547461315834156459370805391367771571385366796471316891930820870861085481 : Int) = (109226676301476981831825085111662136443755246262518878144852515625 : Int) * 1865255797574958492639560242096120822268429052721 * 1365743679309905681629561 := rfl
  have hBridge15 : (q11EdgeS003G031082P05LogP2 * (q11EdgeS003G031082P05LogY ^ 2)) = N3.frac (109226676301476981831825085111662136443755246262518878144852515625) (2547461315834156459370805391367771571385366796471316891930820870861085481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2547461315834156459370805391367771571385366796471316891930820870861085481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2547461315834156459370805391367771571385366796471316891930820870861085481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109226676301476981831825085111662136443755246262518878144852515625 : Int) * 2547461315834156459370805391367771571385366796471316891930820870861085481 = (109226676301476981831825085111662136443755246262518878144852515625 : Int) * 2547461315834156459370805391367771571385366796471316891930820870861085481 := rfl
  have hBridge19 : (q11EdgeS003G031082P05LogP2 * (q11EdgeS003G031082P05LogY ^ 2)) = q11EdgeS003G031082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 2 q11EdgeS003G031082P05LogP2 q11EdgeS003G031082P05LogP3 q11EdgeS003G031082P05LogP2_exact hBridge19
theorem q11EdgeS003G031082P05LogP4_exact : (q11EdgeS003G031082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P05LogP4 := by
  have hBridge1 : q11EdgeS003G031082P05LogP4 = N3.frac (522121557355304172481094164167717073790031960860756762801349432973460084527941750390625) (3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841) := rfl
  have hBridge2 : q11EdgeS003G031082P05LogP3 = N3.frac (109226676301476981831825085111662136443755246262518878144852515625) (2547461315834156459370805391367771571385366796471316891930820870861085481) := rfl
  have hBridge3 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt4 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge8 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge10 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge9.trans hBridge8
  have hInt11 : (2547461315834156459370805391367771571385366796471316891930820870861085481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109226676301476981831825085111662136443755246262518878144852515625 : Int) * (4780165203546012828025 : Int) * (3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841 : Int) = (522121557355304172481094164167717073790031960860756762801349432973460084527941750390625 : Int) * 2547461315834156459370805391367771571385366796471316891930820870861085481 * 1365743679309905681629561 := rfl
  have hBridge15 : (q11EdgeS003G031082P05LogP3 * (q11EdgeS003G031082P05LogY ^ 2)) = N3.frac (522121557355304172481094164167717073790031960860756762801349432973460084527941750390625) (3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (522121557355304172481094164167717073790031960860756762801349432973460084527941750390625 : Int) * 3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841 = (522121557355304172481094164167717073790031960860756762801349432973460084527941750390625 : Int) * 3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841 := rfl
  have hBridge19 : (q11EdgeS003G031082P05LogP3 * (q11EdgeS003G031082P05LogY ^ 2)) = q11EdgeS003G031082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 3 q11EdgeS003G031082P05LogP3 q11EdgeS003G031082P05LogP4 q11EdgeS003G031082P05LogP3_exact hBridge19
theorem q11EdgeS003G031082P05LogP5_exact : (q11EdgeS003G031082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P05LogP5 := by
  have hBridge1 : q11EdgeS003G031082P05LogP5 = N3.frac (2495827300491078780879223369871375217503632927432620361794653274242323643753974961950734304685128804697265625) (4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801) := rfl
  have hBridge2 : q11EdgeS003G031082P05LogP4 = N3.frac (522121557355304172481094164167717073790031960860756762801349432973460084527941750390625) (3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841) := rfl
  have hBridge3 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt4 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge8 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge10 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge9.trans hBridge8
  have hInt11 : (3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (522121557355304172481094164167717073790031960860756762801349432973460084527941750390625 : Int) * (4780165203546012828025 : Int) * (4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801 : Int) = (2495827300491078780879223369871375217503632927432620361794653274242323643753974961950734304685128804697265625 : Int) * 3479179190386994532191220414459380838983706358654688398708619473773705963428501869668693397503841 * 1365743679309905681629561 := rfl
  have hBridge15 : (q11EdgeS003G031082P05LogP4 * (q11EdgeS003G031082P05LogY ^ 2)) = N3.frac (2495827300491078780879223369871375217503632927432620361794653274242323643753974961950734304685128804697265625) (4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2495827300491078780879223369871375217503632927432620361794653274242323643753974961950734304685128804697265625 : Int) * 4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801 = (2495827300491078780879223369871375217503632927432620361794653274242323643753974961950734304685128804697265625 : Int) * 4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801 := rfl
  have hBridge19 : (q11EdgeS003G031082P05LogP4 * (q11EdgeS003G031082P05LogY ^ 2)) = q11EdgeS003G031082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 4 q11EdgeS003G031082P05LogP4 q11EdgeS003G031082P05LogP5 q11EdgeS003G031082P05LogP4_exact hBridge19
theorem q11EdgeS003G031082P05LogP6_exact : (q11EdgeS003G031082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P05LogP6 := by
  have hBridge1 : q11EdgeS003G031082P05LogP6 = N3.frac (11930466815867633322893660694754480448616562808803494075979066859362868970330296427923579619864014792213361275687188782890869140625) (6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361) := rfl
  have hBridge2 : q11EdgeS003G031082P05LogP5 = N3.frac (2495827300491078780879223369871375217503632927432620361794653274242323643753974961950734304685128804697265625) (4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801) := rfl
  have hBridge3 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hInt4 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge8 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge10 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge9.trans hBridge8
  have hInt11 : (4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2495827300491078780879223369871375217503632927432620361794653274242323643753974961950734304685128804697265625 : Int) * (4780165203546012828025 : Int) * (6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361 : Int) = (11930466815867633322893660694754480448616562808803494075979066859362868970330296427923579619864014792213361275687188782890869140625 : Int) * 4751666988457592744655987024664882832540687324415806751605261420028343717526180767958218898601365961275162829246636643801 * 1365743679309905681629561 := rfl
  have hBridge15 : (q11EdgeS003G031082P05LogP5 * (q11EdgeS003G031082P05LogY ^ 2)) = N3.frac (11930466815867633322893660694754480448616562808803494075979066859362868970330296427923579619864014792213361275687188782890869140625) (6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11930466815867633322893660694754480448616562808803494075979066859362868970330296427923579619864014792213361275687188782890869140625 : Int) * 6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361 = (11930466815867633322893660694754480448616562808803494075979066859362868970330296427923579619864014792213361275687188782890869140625 : Int) * 6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361 := rfl
  have hBridge19 : (q11EdgeS003G031082P05LogP5 * (q11EdgeS003G031082P05LogY ^ 2)) = q11EdgeS003G031082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05LogY ^ 2) 5 q11EdgeS003G031082P05LogP5 q11EdgeS003G031082P05LogP6 q11EdgeS003G031082P05LogP5_exact hBridge19
def q11EdgeS003G031082P05LogPositive : QI := ⟨((892372304311 : Rat) / 1099511627776), ((892372304313 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082P05LogPositive_exact : logPos q11EdgeS003G031082P05LogArgument q11EdgeS003G031082P05LogK = q11EdgeS003G031082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082P05LogArgument q11EdgeS003G031082P05LogK q11EdgeS003G031082P05LogDown q11EdgeS003G031082P05LogUp q11EdgeS003G031082P05LogY q11EdgeS003G031082P05LogH0 q11EdgeS003G031082P05LogP6 q11EdgeS003G031082P05LogPositive
    q11EdgeS003G031082P05LogDown_exact q11EdgeS003G031082P05LogUp_exact q11EdgeS003G031082P05LogY_exact q11EdgeS003G031082P05LogH0_exact q11EdgeS003G031082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P05LogDown = N3.frac (618894552693) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G031082P05LogUp = N3.frac (1237789105387) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P05LogY = N3.frac (69138738805) (1168650366581) := rfl
  have hBridge7 : q11EdgeS003G031082P05LogH0 = N3.frac (3296755083905133238013342775210834613092514604473967901626421114551304923859626792441950059572613016248639070005728415139868) (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093) := rfl
  have hBridge8 : q11EdgeS003G031082P05LogP6 = N3.frac (11930466815867633322893660694754480448616562808803494075979066859362868970330296427923579619864014792213361275687188782890869140625) (6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (618894552693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618894552692 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1168650366581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1168650366580 rfl
  have hInt15 : (0 : Int) * 1168650366581 ≤ (69138738805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69138738805 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G031082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69138738805 : Int) * (3296755083905133238013342775210834613092514604473967901626421114551304923859626792441950059572613016248639070005728415139868 : Int) * (3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033 : Int) = (227933488650172866341728403240235723120656600539373551172503064125899655902641149287423933293645081261757877597844166748121941194177740 : Int) * 1168650366581 * 3292905223001111772046599008092763802950696315820154078862446164079642196245643272195045696730746611163687840667919194154093 := rfl
  have hBridge21 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogH0) = N3.frac (227933488650172866341728403240235723120656600539373551172503064125899655902641149287423933293645081261757877597844166748121941194177740) (3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (227933488650172866341728403240235723120656600539373551172503064125899655902641149287423933293645081261757877597844166748121941194177740 : Int) * (3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033 : Int) = (455866977300345732683456806480471446241313201078747102345006128251799311805282298574847866587290162523515755195688333496243882388355480 : Int) * 1 * 3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogH0)) = N3.frac (455866977300345732683456806480471446241313201078747102345006128251799311805282298574847866587290162523515755195688333496243882388355480) (3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7584025686224573792797647927843246795940489000028500962432437381019671404732320137610990353666187151708550232161381209928114038396174085048834955694357916741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69138738805 : Int) * (11930466815867633322893660694754480448616562808803494075979066859362868970330296427923579619864014792213361275687188782890869140625 : Int) * (7584025686224573792797647927843246795940489000028500962432437381019671404732320137610990353666187151708550232161381209928114038396174085048834955694357916741 : Int) = (824857429003992329765059033564924857340379759634741931490481528237121066455105659308432879838399308337495933070838142145017654333106689453125 : Int) * 1168650366581 * 6489559155671491847504808948515704137342361381875089405108705058713440530955013784786789982235852200151982927520923849210908715879045145589001361 := rfl
  have hBridge31 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) = N3.frac (824857429003992329765059033564924857340379759634741931490481528237121066455105659308432879838399308337495933070838142145017654333106689453125) (7584025686224573792797647927843246795940489000028500962432437381019671404732320137610990353666187151708550232161381209928114038396174085048834955694357916741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1168650366581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (69138738805 : Int) * (69138738805 : Int) * (1365743679309905681629561 : Int) = (4780165203546012828025 : Int) * 1168650366581 * 1168650366581 := rfl
  have hBridge36 : (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) = N3.frac (4780165203546012828025) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G031082P05LogY ^ 2) = (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogY) := pow_two q11EdgeS003G031082P05LogY
  have hBridge38 : (q11EdgeS003G031082P05LogY ^ 2) = N3.frac (4780165203546012828025) (1365743679309905681629561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1365743679309905681629561 - (4780165203546012828025 : Int) * 1) * (1365743679309905681629561 : Int) = (1360963514106359668801536 : Int) * 1 * 1365743679309905681629561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2)) = N3.frac (1360963514106359668801536) (1365743679309905681629561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7584025686224573792797647927843246795940489000028500962432437381019671404732320137610990353666187151708550232161381209928114038396174085048834955694357916741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1365743679309905681629561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7557481250224395454891183969855037805297872753712890127375210460398327639692901989602721467465339566586254219191251775821700707696805102899288892675998089216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1360963514106359668801536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (824857429003992329765059033564924857340379759634741931490481528237121066455105659308432879838399308337495933070838142145017654333106689453125 : Int) * 1365743679309905681629561 * (7557481250224395454891183969855037805297872753712890127375210460398327639692901989602721467465339566586254219191251775821700707696805102899288892675998089216 : Int) = (824857429003992329765059033564924857340379759634741931490481528237121066455105659308432879838399308337495933070838142145017654333106689453125 : Int) * 7584025686224573792797647927843246795940489000028500962432437381019671404732320137610990353666187151708550232161381209928114038396174085048834955694357916741 * (1360963514106359668801536 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) / ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2))) = N3.frac (824857429003992329765059033564924857340379759634741931490481528237121066455105659308432879838399308337495933070838142145017654333106689453125) (7557481250224395454891183969855037805297872753712890127375210460398327639692901989602721467465339566586254219191251775821700707696805102899288892675998089216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7557481250224395454891183969855037805297872753712890127375210460398327639692901989602721467465339566586254219191251775821700707696805102899288892675998089216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3778740625112197727445591984927518902648936376856445063687605230199163819846450994801360733732669783293127109595625887910850353848402551449644446337999044608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (824857429003992329765059033564924857340379759634741931490481528237121066455105659308432879838399308337495933070838142145017654333106689453125 : Int) * (3778740625112197727445591984927518902648936376856445063687605230199163819846450994801360733732669783293127109595625887910850353848402551449644446337999044608 : Int) = (824857429003992329765059033564924857340379759634741931490481528237121066455105659308432879838399308337495933070838142145017654333106689453125 : Int) * 1 * 7557481250224395454891183969855037805297872753712890127375210460398327639692901989602721467465339566586254219191251775821700707696805102899288892675998089216 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) / ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2)))) = N3.frac (824857429003992329765059033564924857340379759634741931490481528237121066455105659308432879838399308337495933070838142145017654333106689453125) (3778740625112197727445591984927518902648936376856445063687605230199163819846450994801360733732669783293127109595625887910850353848402551449644446337999044608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G031082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G031082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G031082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1237789105387 : Int) * 549755813888 - (618894552693 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G031082P05LogUp - q11EdgeS003G031082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1237789105386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (618894552693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1237789105386 : Int) = (1 : Int) * 1099511627776 * (618894552693 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G031082P05LogUp - q11EdgeS003G031082P05LogDown) / q11EdgeS003G031082P05LogDown) = N3.frac (1) (1237789105386) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3778740625112197727445591984927518902648936376856445063687605230199163819846450994801360733732669783293127109595625887910850353848402551449644446337999044608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((455866977300345732683456806480471446241313201078747102345006128251799311805282298574847866587290162523515755195688333496243882388355480 : Int) * 3778740625112197727445591984927518902648936376856445063687605230199163819846450994801360733732669783293127109595625887910850353848402551449644446337999044608 - (824857429003992329765059033564924857340379759634741931490481528237121066455105659308432879838399308337495933070838142145017654333106689453125 : Int) * 3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033) * (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 : Int) = (103403053898620246539767921235391744950531601912284175740610054751002988848989028566882759476575708424814231350437296976386692388876499400431614457823659331005 : Int) * 3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033 * 3778740625112197727445591984927518902648936376856445063687605230199163819846450994801360733732669783293127109595625887910850353848402551449644446337999044608 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) / ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2))))) = N3.frac (103403053898620246539767921235391744950531601912284175740610054751002988848989028566882759476575708424814231350437296976386692388876499400431614457823659331005) (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G031082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((103403053898620246539767921235391744950531601912284175740610054751002988848989028566882759476575708424814231350437296976386692388876499400431614457823659331005 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448) * (416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000 : Int) = (337812262388548121861193979140410190221553649137692954709196978221960316405322277581237185041192565129310298243057803753842983726526961698352008197317394685649471536494910433 : Int) * 872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) / ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2))))) + ((q11EdgeS003G031082P05LogK : Rat) * L2.lo)) = N3.frac (337812262388548121861193979140410190221553649137692954709196978221960316405322277581237185041192565129310298243057803753842983726526961698352008197317394685649471536494910433) (416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3778740625112197727445591984927518902648936376856445063687605230199163819846450994801360733732669783293127109595625887910850353848402551449644446337999044608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((455866977300345732683456806480471446241313201078747102345006128251799311805282298574847866587290162523515755195688333496243882388355480 : Int) * 3778740625112197727445591984927518902648936376856445063687605230199163819846450994801360733732669783293127109595625887910850353848402551449644446337999044608 + (824857429003992329765059033564924857340379759634741931490481528237121066455105659308432879838399308337495933070838142145017654333106689453125 : Int) * 3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033) * (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 : Int) = (103403053898620627623900121079848096407805108907568266996059006001775337451455074116815461735390308920804716690917748899507771116098170398587916353114186674755 : Int) * 3848254895976738825372812439421919403971778898952429213930500093126051127121786951974896518016433580390267261992416086134666896651566033 * 3778740625112197727445591984927518902648936376856445063687605230199163819846450994801360733732669783293127109595625887910850353848402551449644446337999044608 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) / ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2))))) = N3.frac (103403053898620627623900121079848096407805108907568266996059006001775337451455074116815461735390308920804716690917748899507771116098170398587916353114186674755) (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1237789105386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((103403053898620627623900121079848096407805108907568266996059006001775337451455074116815461735390308920804716690917748899507771116098170398587916353114186674755 : Int) * 1237789105386 + (1 : Int) * 872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448) * (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 : Int) = (103403053899325827791362178689734376277025764906954148718851265079475027500176198127337574314283608255540283923699930651271265127403672835834733975254750163523 : Int) * 872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 * 1237789105386 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) / ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2))))) + ((q11EdgeS003G031082P05LogUp - q11EdgeS003G031082P05LogDown) / q11EdgeS003G031082P05LogDown)) = N3.frac (103403053899325827791362178689734376277025764906954148718851265079475027500176198127337574314283608255540283923699930651271265127403672835834733975254750163523) (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G031082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((103403053899325827791362178689734376277025764906954148718851265079475027500176198127337574314283608255540283923699930651271265127403672835834733975254750163523 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448) * (416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000 : Int) = (337812262388884569220501814976221590158961187906074183082129943801720809426762309762324117070960760286611803762331027819063475660751931092802446672530479775286688041118360607 : Int) * 872889084400917675039931748518256866511904303053838809711836808176006842384530179799114329492246719940712362316589580107406431738980989384867867104077779304448 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) / ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2))))) + ((q11EdgeS003G031082P05LogUp - q11EdgeS003G031082P05LogDown) / q11EdgeS003G031082P05LogDown)) + ((q11EdgeS003G031082P05LogK : Rat) * L2.hi)) = N3.frac (337812262388884569220501814976221590158961187906074183082129943801720809426762309762324117070960760286611803762331027819063475660751931092802446672530479775286688041118360607) (416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (892372304311 : Int) * 416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000 ≤ (337812262388548121861193979140410190221553649137692954709196978221960316405322277581237185041192565129310298243057803753842983726526961698352008197317394685649471536494910433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252673720927920117902070776759666253677902198837862723821281471330089028367112513596018011560483058767396226526391596496349564433960724278868306321033412845698759727154987008 rfl
  have hInt114 : (337812262388548121861193979140410190221553649137692954709196978221960316405322277581237185041192565129310298243057803753842983726526961698352008197317394685649471536494910433 : Int) * 1099511627776 < ((892372304311 : Int)+1) * 416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163552229504341194124874217460236198081390548208531056749624599463066089804832190363978369003370548382067599804074473730036711686692899962420769103198011154301240272845012991 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) / ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2))))) + ((q11EdgeS003G031082P05LogK : Rat) * L2.lo))) = N3.frac (892372304311) 1099511627776 := root129_rdn_cert (892372304311 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((892372304313 : Int)-1) * 416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000 < (337812262388884569220501814976221590158961187906074183082129943801720809426762309762324117070960760286611803762331027819063475660751931092802446672530479775286688041118360607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206375554189154130379903601456071266635280100637389907183814642756752161191884046648321576354848156729483132638084601221138112189289728876057846258612777153961490483125420031 rfl
  have hInt118 : (337812262388884569220501814976221590158961187906074183082129943801720809426762309762324117070960760286611803762331027819063475660751931092802446672530479775286688041118360607 : Int) * 1099511627776 ≤ (892372304313 : Int) * 416225950432261312026944994219902451759292747046393780570906070793155118171944703959996380563853607149463826330466070226386276120653624241289075424231424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209850396243107181647041392763831185124012646409003873387091428036402956980060657311674804209005450419980693692381469005248163931363895365231229165618646846038509516874579968 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) / ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2))))) + ((q11EdgeS003G031082P05LogUp - q11EdgeS003G031082P05LogDown) / q11EdgeS003G031082P05LogDown)) + ((q11EdgeS003G031082P05LogK : Rat) * L2.hi))) = N3.frac (892372304313) 1099511627776 := root129_rup_cert (892372304313 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G031082P05LogPositive.lo = N3.frac (892372304311) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G031082P05LogPositive.hi = N3.frac (892372304313) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (892372304311 : Int) * 1099511627776 = (892372304311 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) / ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2))))) + ((q11EdgeS003G031082P05LogK : Rat) * L2.lo))) = q11EdgeS003G031082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (892372304313 : Int) * 1099511627776 = (892372304313 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G031082P05LogY * q11EdgeS003G031082P05LogP6) / ((1 : Rat) - (q11EdgeS003G031082P05LogY ^ 2))))) + ((q11EdgeS003G031082P05LogUp - q11EdgeS003G031082P05LogDown) / q11EdgeS003G031082P05LogDown)) + ((q11EdgeS003G031082P05LogK : Rat) * L2.hi))) = q11EdgeS003G031082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G031082P05LogValue : QI := ⟨((892372304311 : Rat) / 1099511627776), ((892372304313 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082P05LogValue_exact : logI q11EdgeS003G031082P05LogArgument = q11EdgeS003G031082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082P05LogArgument q11EdgeS003G031082P05LogK q11EdgeS003G031082P05LogPositive q11EdgeS003G031082P05LogValue q11EdgeS003G031082P05LogK_exact q11EdgeS003G031082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P05LogArgument = N3.frac (948177129151216317659448112935331791003929) (421126577280607200823844191660186506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (421126577280607200823844191660186506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421126577280607200823844191660186506249999 rfl
  have hInt7 : (0 : Int) * 421126577280607200823844191660186506250000 < (948177129151216317659448112935331791003929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 948177129151216317659448112935331791003928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P05LogPositive.lo = N3.frac (892372304311) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G031082P05LogPositive.hi = N3.frac (892372304313) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G031082P05LogValue.lo = N3.frac (892372304311) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G031082P05LogValue.hi = N3.frac (892372304313) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (892372304311 : Int) * 1099511627776 = (892372304311 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G031082P05LogPositive.lo = q11EdgeS003G031082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (892372304313 : Int) * 1099511627776 = (892372304313 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G031082P05LogPositive.hi = q11EdgeS003G031082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082P05AtanMagnitude : Rat := ((932578983931072919173 : Rat) / 280131340412500000000)
def q11EdgeS003G031082P05AtanReduced : Rat := ((280131340412500000000 : Rat) / 932578983931072919173)
def q11EdgeS003G031082P05AtanRatio : Rat := ((11055669277583945931 : Rat) / 235908663302164216276)
def q11EdgeS003G031082P05AtanDown : Rat := ((51527725829 : Rat) / 1099511627776)
def q11EdgeS003G031082P05AtanUp : Rat := ((25763862915 : Rat) / 549755813888)
def q11EdgeS003G031082P05AtanIndex : Nat := 1
theorem q11EdgeS003G031082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082P05AtanArgument = q11EdgeS003G031082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082P05AtanArgument = N3.frac (932578983931072919173) (280131340412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (280131340412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280131340412499999999 rfl
  have hInt5 : (0 : Int) * 280131340412500000000 ≤ (932578983931072919173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 932578983931072919173 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082P05AtanMagnitude = N3.frac (932578983931072919173) (280131340412500000000) := rfl
  have hInt8 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (932578983931072919173 : Int) * 280131340412500000000 = (932578983931072919173 : Int) * 280131340412500000000 := rfl
  have hBridge11 : q11EdgeS003G031082P05AtanArgument = q11EdgeS003G031082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082P05AtanMagnitude = q11EdgeS003G031082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G031082P05AtanMagnitude = N3.frac (932578983931072919173) (280131340412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (280131340412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280131340412499999999 rfl
  have hInt5 : (1 : Int) * 280131340412500000000 < (932578983931072919173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652447643518572919172 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (280131340412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (932578983931072919173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (932578983931072919173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 280131340412500000000 * (932578983931072919173 : Int) = (280131340412500000000 : Int) * 1 * (932578983931072919173 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082P05AtanMagnitude) = N3.frac (280131340412500000000) (932578983931072919173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082P05AtanReduced = N3.frac (280131340412500000000) (932578983931072919173) := rfl
  have hInt14 : (932578983931072919173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (932578983931072919173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (280131340412500000000 : Int) * 932578983931072919173 = (280131340412500000000 : Int) * 932578983931072919173 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082P05AtanMagnitude) = q11EdgeS003G031082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082P05AtanIndex_exact : atIdx q11EdgeS003G031082P05AtanReduced = q11EdgeS003G031082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G031082P05AtanReduced = N3.frac (280131340412500000000) (932578983931072919173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (932578983931072919173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 932578983931072919172 rfl
  have hInt12 : (1 : Int) * 932578983931072919173 ≤ (280131340412500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1308471739368927080827 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (932578983931072919173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 932578983931072919172 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (280131340412500000000 : Int) * 8 < (3 : Int) * 932578983931072919173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556686228493218757518 rfl
  have hBridge25 : q11EdgeS003G031082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G031082P05AtanIndex]
theorem q11EdgeS003G031082P05AtanRatio_exact : (q11EdgeS003G031082P05AtanReduced - (q11EdgeS003G031082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082P05AtanReduced * ((q11EdgeS003G031082P05AtanIndex : Rat) / 4)) = q11EdgeS003G031082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G031082P05AtanReduced = N3.frac (280131340412500000000) (932578983931072919173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G031082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G031082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (932578983931072919173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3730315935724291676692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((280131340412500000000 : Int) * 4 - (1 : Int) * 932578983931072919173) * (3730315935724291676692 : Int) = (187946377718927080827 : Int) * 932578983931072919173 * 4 := rfl
  have hBridge16 : (q11EdgeS003G031082P05AtanReduced - ((q11EdgeS003G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (187946377718927080827) (3730315935724291676692) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (932578983931072919173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (932578983931072919173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (280131340412500000000 : Int) * (1 : Int) * (932578983931072919173 : Int) = (70032835103125000000 : Int) * 932578983931072919173 * 4 := rfl
  have hBridge22 : (q11EdgeS003G031082P05AtanReduced * ((q11EdgeS003G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (70032835103125000000) (932578983931072919173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (932578983931072919173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (932578983931072919173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 932578983931072919173 + (70032835103125000000 : Int) * 1) * (932578983931072919173 : Int) = (1002611819034197919173 : Int) * 1 * 932578983931072919173 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082P05AtanReduced * ((q11EdgeS003G031082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1002611819034197919173) (932578983931072919173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3730315935724291676692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (932578983931072919173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235908663302164216276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1002611819034197919173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (187946377718927080827 : Int) * 932578983931072919173 * (235908663302164216276 : Int) = (11055669277583945931 : Int) * 3730315935724291676692 * (1002611819034197919173 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P05AtanReduced - ((q11EdgeS003G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P05AtanReduced * ((q11EdgeS003G031082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11055669277583945931) (235908663302164216276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082P05AtanRatio = N3.frac (11055669277583945931) (235908663302164216276) := rfl
  have hInt35 : (235908663302164216276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (235908663302164216276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11055669277583945931 : Int) * 235908663302164216276 = (11055669277583945931 : Int) * 235908663302164216276 := rfl
  have hBridge38 : ((q11EdgeS003G031082P05AtanReduced - ((q11EdgeS003G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P05AtanReduced * ((q11EdgeS003G031082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082P05AtanDown_exact : rdn q11EdgeS003G031082P05AtanRatio = q11EdgeS003G031082P05AtanDown := by
  have hBridge1 : q11EdgeS003G031082P05AtanRatio = N3.frac (11055669277583945931) (235908663302164216276) := rfl
  have hInt2 : 0 < (235908663302164216276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51527725829 : Int) * 235908663302164216276 ≤ (11055669277583945931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229646860474594386652 rfl
  have hInt4 : (11055669277583945931 : Int) * 1099511627776 < ((51527725829 : Int)+1) * 235908663302164216276 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6261802827569829623 rfl
  have hBridge5 : (rdn q11EdgeS003G031082P05AtanRatio) = N3.frac (51527725829) 1099511627776 := root129_rdn_cert (51527725829 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51527725829 : Int) * 1099511627776 = (51527725829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082P05AtanRatio) = q11EdgeS003G031082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082P05AtanUp_exact : rup q11EdgeS003G031082P05AtanRatio = q11EdgeS003G031082P05AtanUp := by
  have hBridge1 : q11EdgeS003G031082P05AtanRatio = N3.frac (11055669277583945931) (235908663302164216276) := rfl
  have hInt2 : 0 < (235908663302164216276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51527725830 : Int)-1) * 235908663302164216276 < (11055669277583945931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229646860474594386651 rfl
  have hInt4 : (11055669277583945931 : Int) * 1099511627776 ≤ (51527725830 : Int) * 235908663302164216276 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6261802827569829624 rfl
  have hBridge5 : (rup q11EdgeS003G031082P05AtanRatio) = N3.frac (51527725830) 1099511627776 := root129_rup_cert (51527725830 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P05AtanUp = N3.frac (25763862915) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51527725830 : Int) * 549755813888 = (25763862915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082P05AtanRatio) = q11EdgeS003G031082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082P05AtanH0 : Rat := ((8940954125288855266866212947754167389489978277051454649128774627363060927142269539726643351931304809375784340834314549192093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G031082P05AtanH1 : Rat := ((2463819138917661470360540787710982570001787487129529720719683119900666616132570090390055402690376667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G031082P05AtanH2 : Rat := ((1222507472074736535180144491458356472155846165964975817285227757008756877293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G031082P05AtanH3 : Rat := ((144441949553533546035636716305908700406566249823695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G031082P05AtanH4 : Rat := ((13274288056998943578132767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G031082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P05AtanP1 : Rat := ((2655106529108593737241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G031082P05AtanP2 : Rat := ((7049590680915083722525971692745967350292081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G031082P05AtanP3 : Rat := ((18717414244440735884320226688676501372981593884296832248717088521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G031082P05AtanP4 : Rat := ((49696728768444793764314970425483579633212585619171728820587196363243892279196011310561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G031082P05AtanP5 : Rat := ((131950109028436654605308904655399815447181811139483551443181084689452466843064998529993478015763325282302201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G031082P05AtanP6 : Rat := ((350341595997992963774228942679612532854993490616958861637733034074129495202125665236876151040521332884878854627921066362949967441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G031082P05AtanH6_exact : hsum (-q11EdgeS003G031082P05AtanDown ^ 2) 6 0 = q11EdgeS003G031082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge8 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (-2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082P05AtanH5_exact : hsum (-q11EdgeS003G031082P05AtanDown ^ 2) 5 1 = q11EdgeS003G031082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge8 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (-2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2655106529108593737241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH6)) = q11EdgeS003G031082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P05AtanDown ^ 2) 5 0 q11EdgeS003G031082P05AtanH6 q11EdgeS003G031082P05AtanH5 q11EdgeS003G031082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f9343a52f6b9e64b : q11EdgeS003G031082P05AtanH4 = N3.frac (13274288056998943578132767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanH4_exact : hsum (-q11EdgeS003G031082P05AtanDown ^ 2) 4 2 = q11EdgeS003G031082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge8 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (-2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P05AtanH4 = N3.frac (13274288056998943578132767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9343a52f6b9e64b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2655106529108593737241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2655106529108593737241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH5) = N3.frac (-2655106529108593737241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2655106529108593737241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13274288056998943578132767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH5)) = N3.frac (13274288056998943578132767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13274288056998943578132767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13274288056998943578132767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH5)) = q11EdgeS003G031082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P05AtanDown ^ 2) 4 1 q11EdgeS003G031082P05AtanH5 q11EdgeS003G031082P05AtanH4 q11EdgeS003G031082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78d1944bdefdac31 : q11EdgeS003G031082P05AtanH3 = N3.frac (144441949553533546035636716305908700406566249823695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanH3_exact : hsum (-q11EdgeS003G031082P05AtanDown ^ 2) 3 3 = q11EdgeS003G031082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge8 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (-2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P05AtanH3 = N3.frac (144441949553533546035636716305908700406566249823695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78d1944bdefdac31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P05AtanH4 = N3.frac (13274288056998943578132767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9343a52f6b9e64b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2655106529108593737241 : Int) * (13274288056998943578132767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-35244648889406123789726019000474077053010275847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH4) = N3.frac (-35244648889406123789726019000474077053010275847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-35244648889406123789726019000474077053010275847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144441949553533546035636716305908700406566249823695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH4)) = N3.frac (144441949553533546035636716305908700406566249823695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144441949553533546035636716305908700406566249823695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144441949553533546035636716305908700406566249823695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH4)) = q11EdgeS003G031082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P05AtanDown ^ 2) 3 2 q11EdgeS003G031082P05AtanH4 q11EdgeS003G031082P05AtanH3 q11EdgeS003G031082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_67d887fd7f9e681c : q11EdgeS003G031082P05AtanH2 = N3.frac (1222507472074736535180144491458356472155846165964975817285227757008756877293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanH2_exact : hsum (-q11EdgeS003G031082P05AtanDown ^ 2) 2 4 = q11EdgeS003G031082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge8 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (-2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P05AtanH2 = N3.frac (1222507472074736535180144491458356472155846165964975817285227757008756877293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67d887fd7f9e681c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P05AtanH3 = N3.frac (144441949553533546035636716305908700406566249823695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78d1944bdefdac31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2655106529108593737241 : Int) * (144441949553533546035636716305908700406566249823695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-383508763336761044216135311297211862520034913965624138609068097405725495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH3) = N3.frac (-383508763336761044216135311297211862520034913965624138609068097405725495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-383508763336761044216135311297211862520034913965624138609068097405725495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222507472074736535180144491458356472155846165964975817285227757008756877293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH3)) = N3.frac (1222507472074736535180144491458356472155846165964975817285227757008756877293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222507472074736535180144491458356472155846165964975817285227757008756877293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222507472074736535180144491458356472155846165964975817285227757008756877293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH3)) = q11EdgeS003G031082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P05AtanDown ^ 2) 2 3 q11EdgeS003G031082P05AtanH3 q11EdgeS003G031082P05AtanH2 q11EdgeS003G031082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bba49ed5436a2385 : q11EdgeS003G031082P05AtanH1 = N3.frac (2463819138917661470360540787710982570001787487129529720719683119900666616132570090390055402690376667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanH1_exact : hsum (-q11EdgeS003G031082P05AtanDown ^ 2) 1 5 = q11EdgeS003G031082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge8 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (-2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P05AtanH1 = N3.frac (2463819138917661470360540787710982570001787487129529720719683119900666616132570090390055402690376667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bba49ed5436a2385
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P05AtanH2 = N3.frac (1222507472074736535180144491458356472155846165964975817285227757008756877293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67d887fd7f9e681c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2655106529108593737241 : Int) * (1222507472074736535180144491458356472155846165964975817285227757008756877293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3245887570989674805709282914850122364336236192404228569149937133997167144069744886465807721368613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH2) = N3.frac (-3245887570989674805709282914850122364336236192404228569149937133997167144069744886465807721368613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3245887570989674805709282914850122364336236192404228569149937133997167144069744886465807721368613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463819138917661470360540787710982570001787487129529720719683119900666616132570090390055402690376667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH2)) = N3.frac (2463819138917661470360540787710982570001787487129529720719683119900666616132570090390055402690376667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463819138917661470360540787710982570001787487129529720719683119900666616132570090390055402690376667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463819138917661470360540787710982570001787487129529720719683119900666616132570090390055402690376667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH2)) = q11EdgeS003G031082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P05AtanDown ^ 2) 1 4 q11EdgeS003G031082P05AtanH2 q11EdgeS003G031082P05AtanH1 q11EdgeS003G031082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cf535f1e33a406b8 : q11EdgeS003G031082P05AtanH0 = N3.frac (8940954125288855266866212947754167389489978277051454649128774627363060927142269539726643351931304809375784340834314549192093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanH0_exact : hsum (-q11EdgeS003G031082P05AtanDown ^ 2) 0 6 = q11EdgeS003G031082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge8 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (-2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P05AtanH0 = N3.frac (8940954125288855266866212947754167389489978277051454649128774627363060927142269539726643351931304809375784340834314549192093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf535f1e33a406b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P05AtanH1 = N3.frac (2463819138917661470360540787710982570001787487129529720719683119900666616132570090390055402690376667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bba49ed5436a2385
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2655106529108593737241 : Int) * (2463819138917661470360540787710982570001787487129529720719683119900666616132570090390055402690376667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6541702282282996291546983236268755062452295101804822829460043050283083146085199665077797184372776549620150051255515355747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH1) = N3.frac (-6541702282282996291546983236268755062452295101804822829460043050283083146085199665077797184372776549620150051255515355747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6541702282282996291546983236268755062452295101804822829460043050283083146085199665077797184372776549620150051255515355747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940954125288855266866212947754167389489978277051454649128774627363060927142269539726643351931304809375784340834314549192093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH1)) = N3.frac (8940954125288855266866212947754167389489978277051454649128774627363060927142269539726643351931304809375784340834314549192093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940954125288855266866212947754167389489978277051454649128774627363060927142269539726643351931304809375784340834314549192093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940954125288855266866212947754167389489978277051454649128774627363060927142269539726643351931304809375784340834314549192093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P05AtanDown ^ 2)) * q11EdgeS003G031082P05AtanH1)) = q11EdgeS003G031082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P05AtanDown ^ 2) 0 5 q11EdgeS003G031082P05AtanH1 q11EdgeS003G031082P05AtanH0 q11EdgeS003G031082P05AtanH1_exact hBridge33
theorem q11EdgeS003G031082P05AtanP0_exact : (q11EdgeS003G031082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G031082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62b30fd2b27897d3 : q11EdgeS003G031082P05AtanP1 = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanP1_exact : (q11EdgeS003G031082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G031082P05AtanP1 = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62b30fd2b27897d3
  have hBridge2 : q11EdgeS003G031082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge10 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2655106529108593737241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P05AtanP0 * (q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2655106529108593737241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2655106529108593737241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P05AtanP0 * (q11EdgeS003G031082P05AtanDown ^ 2)) = q11EdgeS003G031082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05AtanDown ^ 2) 0 q11EdgeS003G031082P05AtanP0 q11EdgeS003G031082P05AtanP1 q11EdgeS003G031082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aec2a5289cf78422 : q11EdgeS003G031082P05AtanP2 = N3.frac (7049590680915083722525971692745967350292081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanP2_exact : (q11EdgeS003G031082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G031082P05AtanP2 = N3.frac (7049590680915083722525971692745967350292081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aec2a5289cf78422
  have hBridge2 : q11EdgeS003G031082P05AtanP1 = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62b30fd2b27897d3
  have hBridge3 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge10 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2655106529108593737241 : Int) * (2655106529108593737241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7049590680915083722525971692745967350292081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P05AtanP1 * (q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (7049590680915083722525971692745967350292081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7049590680915083722525971692745967350292081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7049590680915083722525971692745967350292081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P05AtanP1 * (q11EdgeS003G031082P05AtanDown ^ 2)) = q11EdgeS003G031082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05AtanDown ^ 2) 1 q11EdgeS003G031082P05AtanP1 q11EdgeS003G031082P05AtanP2 q11EdgeS003G031082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9713353b84b82c75 : q11EdgeS003G031082P05AtanP3 = N3.frac (18717414244440735884320226688676501372981593884296832248717088521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanP3_exact : (q11EdgeS003G031082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G031082P05AtanP3 = N3.frac (18717414244440735884320226688676501372981593884296832248717088521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9713353b84b82c75
  have hBridge2 : q11EdgeS003G031082P05AtanP2 = N3.frac (7049590680915083722525971692745967350292081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aec2a5289cf78422
  have hBridge3 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge10 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7049590680915083722525971692745967350292081 : Int) * (2655106529108593737241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (18717414244440735884320226688676501372981593884296832248717088521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P05AtanP2 * (q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (18717414244440735884320226688676501372981593884296832248717088521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18717414244440735884320226688676501372981593884296832248717088521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (18717414244440735884320226688676501372981593884296832248717088521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P05AtanP2 * (q11EdgeS003G031082P05AtanDown ^ 2)) = q11EdgeS003G031082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05AtanDown ^ 2) 2 q11EdgeS003G031082P05AtanP2 q11EdgeS003G031082P05AtanP3 q11EdgeS003G031082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_04d399b322fbf916 : q11EdgeS003G031082P05AtanP4 = N3.frac (49696728768444793764314970425483579633212585619171728820587196363243892279196011310561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanP4_exact : (q11EdgeS003G031082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G031082P05AtanP4 = N3.frac (49696728768444793764314970425483579633212585619171728820587196363243892279196011310561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04d399b322fbf916
  have hBridge2 : q11EdgeS003G031082P05AtanP3 = N3.frac (18717414244440735884320226688676501372981593884296832248717088521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9713353b84b82c75
  have hBridge3 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge10 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18717414244440735884320226688676501372981593884296832248717088521 : Int) * (2655106529108593737241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (49696728768444793764314970425483579633212585619171728820587196363243892279196011310561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P05AtanP3 * (q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (49696728768444793764314970425483579633212585619171728820587196363243892279196011310561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49696728768444793764314970425483579633212585619171728820587196363243892279196011310561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (49696728768444793764314970425483579633212585619171728820587196363243892279196011310561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P05AtanP3 * (q11EdgeS003G031082P05AtanDown ^ 2)) = q11EdgeS003G031082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05AtanDown ^ 2) 3 q11EdgeS003G031082P05AtanP3 q11EdgeS003G031082P05AtanP4 q11EdgeS003G031082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5c9f65bb3d1517cd : q11EdgeS003G031082P05AtanP5 = N3.frac (131950109028436654605308904655399815447181811139483551443181084689452466843064998529993478015763325282302201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanP5_exact : (q11EdgeS003G031082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G031082P05AtanP5 = N3.frac (131950109028436654605308904655399815447181811139483551443181084689452466843064998529993478015763325282302201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c9f65bb3d1517cd
  have hBridge2 : q11EdgeS003G031082P05AtanP4 = N3.frac (49696728768444793764314970425483579633212585619171728820587196363243892279196011310561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04d399b322fbf916
  have hBridge3 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge10 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49696728768444793764314970425483579633212585619171728820587196363243892279196011310561 : Int) * (2655106529108593737241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (131950109028436654605308904655399815447181811139483551443181084689452466843064998529993478015763325282302201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P05AtanP4 * (q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (131950109028436654605308904655399815447181811139483551443181084689452466843064998529993478015763325282302201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131950109028436654605308904655399815447181811139483551443181084689452466843064998529993478015763325282302201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (131950109028436654605308904655399815447181811139483551443181084689452466843064998529993478015763325282302201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P05AtanP4 * (q11EdgeS003G031082P05AtanDown ^ 2)) = q11EdgeS003G031082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05AtanDown ^ 2) 4 q11EdgeS003G031082P05AtanP4 q11EdgeS003G031082P05AtanP5 q11EdgeS003G031082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4ec7e15beb2e1147 : q11EdgeS003G031082P05AtanP6 = N3.frac (350341595997992963774228942679612532854993490616958861637733034074129495202125665236876151040521332884878854627921066362949967441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanP6_exact : (q11EdgeS003G031082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G031082P05AtanP6 = N3.frac (350341595997992963774228942679612532854993490616958861637733034074129495202125665236876151040521332884878854627921066362949967441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4ec7e15beb2e1147
  have hBridge2 : q11EdgeS003G031082P05AtanP5 = N3.frac (131950109028436654605308904655399815447181811139483551443181084689452466843064998529993478015763325282302201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c9f65bb3d1517cd
  have hBridge3 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51527725829 : Int) * (51527725829 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655106529108593737241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P05AtanDown ^ 2) = (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanDown) := pow_two q11EdgeS003G031082P05AtanDown
  have hBridge10 : (q11EdgeS003G031082P05AtanDown ^ 2) = N3.frac (2655106529108593737241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131950109028436654605308904655399815447181811139483551443181084689452466843064998529993478015763325282302201 : Int) * (2655106529108593737241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (350341595997992963774228942679612532854993490616958861637733034074129495202125665236876151040521332884878854627921066362949967441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P05AtanP5 * (q11EdgeS003G031082P05AtanDown ^ 2)) = N3.frac (350341595997992963774228942679612532854993490616958861637733034074129495202125665236876151040521332884878854627921066362949967441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (350341595997992963774228942679612532854993490616958861637733034074129495202125665236876151040521332884878854627921066362949967441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (350341595997992963774228942679612532854993490616958861637733034074129495202125665236876151040521332884878854627921066362949967441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P05AtanP5 * (q11EdgeS003G031082P05AtanDown ^ 2)) = q11EdgeS003G031082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P05AtanDown ^ 2) 5 q11EdgeS003G031082P05AtanP5 q11EdgeS003G031082P05AtanP6 q11EdgeS003G031082P05AtanP5_exact hBridge19
def q11EdgeS003G031082P05AtanSeries : QI := ⟨((7240488154265356577815877267124842270159584441219657479553749152816569657247211956110901760573980426263481968001659278509634614415690521676764888040083599562051 : Rat) / (45045 * 2 ^ 520)), ((7240488154405975866367339673383961263768731856364507166557302021073078524564038973101690372910203973842812176968853511737515516893173070258801301645875844311741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G031082P05AtanShifted : QI := ⟨((4302714205509156448129221213151965444339529837938799527597145511195674534313110662901796659455669872659798635193818864388360790662596175576867693055685194685147356195844690899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4302714205522566948546996101844792889200036576281034238717317495043432260933117283643621897209764088476982216353485827360699773704751613411828494519312006758876623040057535533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G031082P05AtanPositive : QI := ⟨((18858658772937929981425972526020605567729396237650892319170464831629184893251584368964984050490123263009694609644367267049529441754980481995275277459302937384608296692088476627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18858658772951340481917472354679773867857275040939926632196436135958947546592728419544754461673741761489236641458444406401299270140398891529541174583484453223381155298933042221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G031082P05AtanValue : QI := ⟨((1406261884687 : Rat) / 1099511627776), ((1406261884689 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4cf1100ba0003caa : q11EdgeS003G031082P05AtanSeries.lo = N3.frac (7240488154265356577815877267124842270159584441219657479553749152816569657247211956110901760573980426263481968001659278509634614415690521676764888040083599562051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4cbbae7825fe32eb : q11EdgeS003G031082P05AtanSeries.hi = N3.frac (7240488154405975866367339673383961263768731856364507166557302021073078524564038973101690372910203973842812176968853511737515516893173070258801301645875844311741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanSeries_exact : atser q11EdgeS003G031082P05AtanRatio = q11EdgeS003G031082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082P05AtanRatio q11EdgeS003G031082P05AtanDown q11EdgeS003G031082P05AtanUp q11EdgeS003G031082P05AtanH0 q11EdgeS003G031082P05AtanP6 q11EdgeS003G031082P05AtanSeries
    q11EdgeS003G031082P05AtanDown_exact q11EdgeS003G031082P05AtanUp_exact q11EdgeS003G031082P05AtanH0_exact q11EdgeS003G031082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P05AtanDown = N3.frac (51527725829) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G031082P05AtanUp = N3.frac (25763862915) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G031082P05AtanH0 = N3.frac (8940954125288855266866212947754167389489978277051454649128774627363060927142269539726643351931304809375784340834314549192093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf535f1e33a406b8
  have hBridge7 : q11EdgeS003G031082P05AtanP6 = N3.frac (350341595997992963774228942679612532854993490616958861637733034074129495202125665236876151040521332884878854627921066362949967441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4ec7e15beb2e1147
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (51527725829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51527725829 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G031082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (51527725829 : Int) * (8940954125288855266866212947754167389489978277051454649128774627363060927142269539726643351931304809375784340834314549192093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (460707032817550649620344848795406638537812256803073157685934892713495444696009409319852502244781831859744524146342049205915901558670097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanH0) = N3.frac (460707032817550649620344848795406638537812256803073157685934892713495444696009409319852502244781831859744524146342049205915901558670097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51527725829 : Int) * (350341595997992963774228942679612532854993490616958861637733034074129495202125665236876151040521332884878854627921066362949967441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18052305705078865071629598014271631180904359198090340280241053700868059490617302216329990651244776310117679241147064515803400125944324733589 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanP6) = N3.frac (18052305705078865071629598014271631180904359198090340280241053700868059490617302216329990651244776310117679241147064515803400125944324733589) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (18052305705078865071629598014271631180904359198090340280241053700868059490617302216329990651244776310117679241147064515803400125944324733589 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (18052305705078865071629598014271631180904359198090340280241053700868059490617302216329990651244776310117679241147064515803400125944324733589 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanP6) / (13 : Rat)) = N3.frac (18052305705078865071629598014271631180904359198090340280241053700868059490617302216329990651244776310117679241147064515803400125944324733589) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((460707032817550649620344848795406638537812256803073157685934892713495444696009409319852502244781831859744524146342049205915901558670097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (18052305705078865071629598014271631180904359198090340280241053700868059490617302216329990651244776310117679241147064515803400125944324733589 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7240488154265356577815877267124842270159584441219657479553749152816569657247211956110901760573980426263481968001659278509634614415690521676764888040083599562051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanH0) - ((q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanP6) / (13 : Rat))) = N3.frac (7240488154265356577815877267124842270159584441219657479553749152816569657247211956110901760573980426263481968001659278509634614415690521676764888040083599562051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((460707032817550649620344848795406638537812256803073157685934892713495444696009409319852502244781831859744524146342049205915901558670097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (18052305705078865071629598014271631180904359198090340280241053700868059490617302216329990651244776310117679241147064515803400125944324733589 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7240488154265356702918355803321377216552698680122061563220958395582627799317714103126554030551884785430317181127959107625151755564847616194327760834254003333821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanH0) + ((q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanP6) / (13 : Rat))) = N3.frac (7240488154265356702918355803321377216552698680122061563220958395582627799317714103126554030551884785430317181127959107625151755564847616194327760834254003333821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25763862915 : Int) * 1099511627776 - (51527725829 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G031082P05AtanUp - q11EdgeS003G031082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7240488154265356702918355803321377216552698680122061563220958395582627799317714103126554030551884785430317181127959107625151755564847616194327760834254003333821 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7240488154405975866367339673383961263768731856364507166557302021073078524564038973101690372910203973842812176968853511737515516893173070258801301645875844311741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanH0) + ((q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P05AtanUp - q11EdgeS003G031082P05AtanDown)) = N3.frac (7240488154405975866367339673383961263768731856364507166557302021073078524564038973101690372910203973842812176968853511737515516893173070258801301645875844311741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G031082P05AtanSeries.lo = N3.frac (7240488154265356577815877267124842270159584441219657479553749152816569657247211956110901760573980426263481968001659278509634614415690521676764888040083599562051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cf1100ba0003caa
  have hBridge52 : q11EdgeS003G031082P05AtanSeries.hi = N3.frac (7240488154405975866367339673383961263768731856364507166557302021073078524564038973101690372910203973842812176968853511737515516893173070258801301645875844311741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cbbae7825fe32eb
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7240488154265356577815877267124842270159584441219657479553749152816569657247211956110901760573980426263481968001659278509634614415690521676764888040083599562051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7240488154265356577815877267124842270159584441219657479553749152816569657247211956110901760573980426263481968001659278509634614415690521676764888040083599562051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanH0) - ((q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanP6) / (13 : Rat))) = q11EdgeS003G031082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7240488154405975866367339673383961263768731856364507166557302021073078524564038973101690372910203973842812176968853511737515516893173070258801301645875844311741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7240488154405975866367339673383961263768731856364507166557302021073078524564038973101690372910203973842812176968853511737515516893173070258801301645875844311741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanH0) + ((q11EdgeS003G031082P05AtanDown * q11EdgeS003G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P05AtanUp - q11EdgeS003G031082P05AtanDown)) = q11EdgeS003G031082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_35f9d84cd18e47df : q11EdgeS003G031082P05AtanShifted.lo = N3.frac (4302714205509156448129221213151965444339529837938799527597145511195674534313110662901796659455669872659798635193818864388360790662596175576867693055685194685147356195844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d4d38824fb4ea9e : q11EdgeS003G031082P05AtanShifted.hi = N3.frac (4302714205522566948546996101844792889200036576281034238717317495043432260933117283643621897209764088476982216353485827360699773704751613411828494519312006758876623040057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanShifted_exact : atanS q11EdgeS003G031082P05AtanReduced = q11EdgeS003G031082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082P05AtanReduced q11EdgeS003G031082P05AtanRatio q11EdgeS003G031082P05AtanIndex q11EdgeS003G031082P05AtanSeries q11EdgeS003G031082P05AtanShifted
    q11EdgeS003G031082P05AtanIndex_exact q11EdgeS003G031082P05AtanRatio_exact q11EdgeS003G031082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082P05AtanSeries.lo = N3.frac (7240488154265356577815877267124842270159584441219657479553749152816569657247211956110901760573980426263481968001659278509634614415690521676764888040083599562051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cf1100ba0003caa
  have hBridge9 : q11EdgeS003G031082P05AtanSeries.hi = N3.frac (7240488154405975866367339673383961263768731856364507166557302021073078524564038973101690372910203973842812176968853511737515516893173070258801301645875844311741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cbbae7825fe32eb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7240488154265356577815877267124842270159584441219657479553749152816569657247211956110901760573980426263481968001659278509634614415690521676764888040083599562051 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4302714205509156448129221213151965444339529837938799527597145511195674534313110662901796659455669872659798635193818864388360790662596175576867693055685194685147356195844690899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G031082P05AtanSeries.lo) = N3.frac (4302714205509156448129221213151965444339529837938799527597145511195674534313110662901796659455669872659798635193818864388360790662596175576867693055685194685147356195844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7240488154405975866367339673383961263768731856364507166557302021073078524564038973101690372910203973842812176968853511737515516893173070258801301645875844311741 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4302714205522566948546996101844792889200036576281034238717317495043432260933117283643621897209764088476982216353485827360699773704751613411828494519312006758876623040057535533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G031082P05AtanSeries.hi) = N3.frac (4302714205522566948546996101844792889200036576281034238717317495043432260933117283643621897209764088476982216353485827360699773704751613411828494519312006758876623040057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082P05AtanShifted.lo = N3.frac (4302714205509156448129221213151965444339529837938799527597145511195674534313110662901796659455669872659798635193818864388360790662596175576867693055685194685147356195844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35f9d84cd18e47df
  have hBridge21 : q11EdgeS003G031082P05AtanShifted.hi = N3.frac (4302714205522566948546996101844792889200036576281034238717317495043432260933117283643621897209764088476982216353485827360699773704751613411828494519312006758876623040057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d4d38824fb4ea9e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4302714205509156448129221213151965444339529837938799527597145511195674534313110662901796659455669872659798635193818864388360790662596175576867693055685194685147356195844690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4302714205509156448129221213151965444339529837938799527597145511195674534313110662901796659455669872659798635193818864388360790662596175576867693055685194685147356195844690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G031082P05AtanSeries.lo) = q11EdgeS003G031082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4302714205522566948546996101844792889200036576281034238717317495043432260933117283643621897209764088476982216353485827360699773704751613411828494519312006758876623040057535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4302714205522566948546996101844792889200036576281034238717317495043432260933117283643621897209764088476982216353485827360699773704751613411828494519312006758876623040057535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G031082P05AtanSeries.hi) = q11EdgeS003G031082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_93f00b607d2acb4c : q11EdgeS003G031082P05AtanPositive.lo = N3.frac (18858658772937929981425972526020605567729396237650892319170464831629184893251584368964984050490123263009694609644367267049529441754980481995275277459302937384608296692088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbe1a3afa73cb48c : q11EdgeS003G031082P05AtanPositive.hi = N3.frac (18858658772951340481917472354679773867857275040939926632196436135958947546592728419544754461673741761489236641458444406401299270140398891529541174583484453223381155298933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P05AtanPositive_exact : atanP q11EdgeS003G031082P05AtanMagnitude = q11EdgeS003G031082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082P05AtanMagnitude q11EdgeS003G031082P05AtanReduced q11EdgeS003G031082P05AtanShifted q11EdgeS003G031082P05AtanPositive
    q11EdgeS003G031082P05AtanReduced_exact q11EdgeS003G031082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P05AtanMagnitude = N3.frac (932578983931072919173) (280131340412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (280131340412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280131340412499999999 rfl
  have hInt7 : (1 : Int) * 280131340412500000000 < (932578983931072919173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652447643518572919172 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082P05AtanShifted.lo = N3.frac (4302714205509156448129221213151965444339529837938799527597145511195674534313110662901796659455669872659798635193818864388360790662596175576867693055685194685147356195844690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35f9d84cd18e47df
  have hBridge24 : q11EdgeS003G031082P05AtanShifted.hi = N3.frac (4302714205522566948546996101844792889200036576281034238717317495043432260933117283643621897209764088476982216353485827360699773704751613411828494519312006758876623040057535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d4d38824fb4ea9e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4302714205522566948546996101844792889200036576281034238717317495043432260933117283643621897209764088476982216353485827360699773704751613411828494519312006758876623040057535533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18858658772937929981425972526020605567729396237650892319170464831629184893251584368964984050490123263009694609644367267049529441754980481995275277459302937384608296692088476627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P05AtanShifted.hi) = N3.frac (18858658772937929981425972526020605567729396237650892319170464831629184893251584368964984050490123263009694609644367267049529441754980481995275277459302937384608296692088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4302714205509156448129221213151965444339529837938799527597145511195674534313110662901796659455669872659798635193818864388360790662596175576867693055685194685147356195844690899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18858658772951340481917472354679773867857275040939926632196436135958947546592728419544754461673741761489236641458444406401299270140398891529541174583484453223381155298933042221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P05AtanShifted.lo) = N3.frac (18858658772951340481917472354679773867857275040939926632196436135958947546592728419544754461673741761489236641458444406401299270140398891529541174583484453223381155298933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082P05AtanPositive.lo = N3.frac (18858658772937929981425972526020605567729396237650892319170464831629184893251584368964984050490123263009694609644367267049529441754980481995275277459302937384608296692088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93f00b607d2acb4c
  have hBridge46 : q11EdgeS003G031082P05AtanPositive.hi = N3.frac (18858658772951340481917472354679773867857275040939926632196436135958947546592728419544754461673741761489236641458444406401299270140398891529541174583484453223381155298933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbe1a3afa73cb48c
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18858658772937929981425972526020605567729396237650892319170464831629184893251584368964984050490123263009694609644367267049529441754980481995275277459302937384608296692088476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18858658772937929981425972526020605567729396237650892319170464831629184893251584368964984050490123263009694609644367267049529441754980481995275277459302937384608296692088476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P05AtanShifted.hi) = q11EdgeS003G031082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18858658772951340481917472354679773867857275040939926632196436135958947546592728419544754461673741761489236641458444406401299270140398891529541174583484453223381155298933042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18858658772951340481917472354679773867857275040939926632196436135958947546592728419544754461673741761489236641458444406401299270140398891529541174583484453223381155298933042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P05AtanShifted.lo) = q11EdgeS003G031082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082P05AtanValue_exact : atanI q11EdgeS003G031082P05AtanArgument = q11EdgeS003G031082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082P05AtanArgument q11EdgeS003G031082P05AtanMagnitude q11EdgeS003G031082P05AtanPositive q11EdgeS003G031082P05AtanValue
    q11EdgeS003G031082P05AtanMagnitude_exact q11EdgeS003G031082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P05AtanArgument = N3.frac (932578983931072919173) (280131340412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (280131340412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280131340412499999999 rfl
  have hInt7 : (0 : Int) * 280131340412500000000 ≤ (932578983931072919173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 932578983931072919173 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P05AtanPositive.lo = N3.frac (18858658772937929981425972526020605567729396237650892319170464831629184893251584368964984050490123263009694609644367267049529441754980481995275277459302937384608296692088476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93f00b607d2acb4c
  have hBridge10 : q11EdgeS003G031082P05AtanPositive.hi = N3.frac (18858658772951340481917472354679773867857275040939926632196436135958947546592728419544754461673741761489236641458444406401299270140398891529541174583484453223381155298933042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbe1a3afa73cb48c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1406261884687 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18858658772937929981425972526020605567729396237650892319170464831629184893251584368964984050490123263009694609644367267049529441754980481995275277459302937384608296692088476627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4641877421158227780495230501263182299588848412803644197565137131539705691704811773844570784571770559010354238175230951958587815098944494425763018072684560072957197164899991552 rfl
  have hInt13 : (18858658772937929981425972526020605567729396237650892319170464831629184893251584368964984050490123263009694609644367267049529441754980481995275277459302937384608296692088476627 : Int) * 1099511627776 < ((1406261884687 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10103110572109943272979182488096738081571015683597341146662348836049328994200044758627119346310264716875814830477363387902431317011996258582955334453659631927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G031082P05AtanPositive.lo) = N3.frac (1406261884687) 1099511627776 := root129_rdn_cert (1406261884687 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1406261884689 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18858658772951340481917472354679773867857275040939926632196436135958947546592728419544754461673741761489236641458444406401299270140398891529541174583484453223381155298933042221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4641890652589881387688050691846193880802004442706287840420862822804771092861396578234090742715975718030518849416666086633134052845698337630820357126612109213317128443444330495 rfl
  have hInt17 : (18858658772951340481917472354679773867857275040939926632196436135958947546592728419544754461673741761489236641458444406401299270140398891529541174583484453223381155298933042221 : Int) * 1099511627776 ≤ (1406261884689 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10103097340678289665786362297513726500357859653694697503806623144784263593043459954237599388166059557855650219235928253227885079265242415377897995399732082786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G031082P05AtanPositive.hi) = N3.frac (1406261884689) 1099511627776 := root129_rup_cert (1406261884689 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082P05AtanValue.lo = N3.frac (1406261884687) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G031082P05AtanValue.hi = N3.frac (1406261884689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1406261884687 : Int) * 1099511627776 = (1406261884687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082P05AtanPositive.lo) = q11EdgeS003G031082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1406261884689 : Int) * 1099511627776 = (1406261884689 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082P05AtanPositive.hi) = q11EdgeS003G031082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082P05 : EV := ⟨⟨((-331831445889 : Rat) / 1099511627776), ((-165915722943 : Rat) / 549755813888)⟩, ⟨((892372304311 : Rat) / 2199023255552), ((892372304313 : Rat) / 2199023255552)⟩, ⟨((1406261884687 : Rat) / 1099511627776), ((1406261884689 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G031082P05AtU_exact : edge q11EdgeS003G031082P05U q11EdgeS003G031082Y = q11EdgeS003G031082P05 := by
  refine q11Edge082_exact q11EdgeS003G031082P05U q11EdgeS003G031082Y q11EdgeS003G031082P05LogArgument q11EdgeS003G031082P05AtanArgument q11EdgeS003G031082P05LogValue q11EdgeS003G031082P05AtanValue q11EdgeS003G031082P05
    q11EdgeS003G031082P05LogArgument_exact q11EdgeS003G031082P05AtanArgument_exact q11EdgeS003G031082P05LogValue_exact q11EdgeS003G031082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P05U = N3.frac (932578983931072919173) (648942661011438822500) := rfl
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
  have hInt18 : (0 : Int) * 648942661011438822500 ≤ (932578983931072919173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 932578983931072919173 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082P05LogValue.lo = N3.frac (892372304311) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G031082P05LogValue.hi = N3.frac (892372304313) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (892372304311 : Int) * (2199023255552 : Int) = (892372304311 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.lo) = N3.frac (892372304311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (892372304313 : Int) * (2199023255552 : Int) = (892372304313 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.hi) = N3.frac (892372304313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082P05AtanValue.lo = N3.frac (1406261884687) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G031082P05AtanValue.hi = N3.frac (1406261884689) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((892372304311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1306650951241 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1306650951241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (932578983931072919173 : Int) * (-1306650951241 : Int) * (1427040003083952140565631467520000 : Int) = (-1218555216460901683415135157043693 : Int) * 648942661011438822500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1218555216460901683415135157043693) (1427040003083952140565631467520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (1406261884687 : Int) * (4459500009637350439267598336 : Int) = (2462112667052361362583671875 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082P05AtanValue.lo) = N3.frac (2462112667052361362583671875) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1218555216460901683415135157043693 : Int) * 4459500009637350439267598336 + (2462112667052361362583671875 : Int) * 1427040003083952140565631467520000) * (1427040003083952140565631467520000 : Int) = (-430679163004146047388360157043693 : Int) * 1427040003083952140565631467520000 * 4459500009637350439267598336 := rfl
  have hBridge57 : ((q11EdgeS003G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P05AtanValue.lo)) = N3.frac (-430679163004146047388360157043693) (1427040003083952140565631467520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((892372304313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1306650951239 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1306650951239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (648942661011438822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (932578983931072919173 : Int) * (-1306650951239 : Int) * (1427040003083952140565631467520000 : Int) = (-1218555216459036525447273011205347 : Int) * 648942661011438822500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1218555216459036525447273011205347) (1427040003083952140565631467520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (1406261884689 : Int) * (4459500009637350439267598336 : Int) = (2462112667055863004338828125 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082P05AtanValue.hi) = N3.frac (2462112667055863004338828125) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1427040003083952140565631467520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1218555216459036525447273011205347 : Int) * 4459500009637350439267598336 + (2462112667055863004338828125 : Int) * 1427040003083952140565631467520000) * (1427040003083952140565631467520000 : Int) = (-430679163001160364058848011205347 : Int) * 1427040003083952140565631467520000 * 4459500009637350439267598336 := rfl
  have hBridge77 : ((q11EdgeS003G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P05AtanValue.hi)) = N3.frac (-430679163001160364058848011205347) (1427040003083952140565631467520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1427040003083952140565631467520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-331831445889 : Int) * 1427040003083952140565631467520000 ≤ (-430679163004146047388360157043693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 896999055557750261024658640863232 rfl
  have hInt80 : (-430679163004146047388360157043693 : Int) * 1099511627776 < ((-331831445889 : Int)+1) * 1427040003083952140565631467520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530040947526201879540972826656767 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P05AtanValue.lo))) = N3.frac (-331831445889) 1099511627776 := root129_rdn_cert (-331831445889 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1427040003083952140565631467520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-331831445886 : Int)-1) * 1427040003083952140565631467520000 < (-430679163001160364058848011205347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1325712587045412830575910325321727 rfl
  have hInt84 : (-430679163001160364058848011205347 : Int) * 1099511627776 ≤ (-331831445886 : Int) * 1427040003083952140565631467520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101327416038539309989721142198272 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P05AtanValue.hi))) = N3.frac (-331831445886) 1099511627776 := root129_rup_cert (-331831445886 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082P05.g.lo = N3.frac (-331831445889) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-331831445889 : Int) * 1099511627776 = (-331831445889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P05AtanValue.lo))) = q11EdgeS003G031082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082P05.g.hi = N3.frac (-165915722943) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-331831445886 : Int) * 549755813888 = (-165915722943 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P05AtanValue.hi))) = q11EdgeS003G031082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082P05.l.lo = N3.frac (892372304311) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (892372304311 : Int) * 2199023255552 = (892372304311 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.lo) = q11EdgeS003G031082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082P05.l.hi = N3.frac (892372304313) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (892372304313 : Int) * 2199023255552 = (892372304313 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P05LogValue.hi) = q11EdgeS003G031082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082P05.a.lo = N3.frac (1406261884687) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1406261884687 : Int) * 1099511627776 = (1406261884687 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G031082P05AtanValue.lo = q11EdgeS003G031082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082P05.a.hi = N3.frac (1406261884689) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1406261884689 : Int) * 1099511627776 = (1406261884689 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G031082P05AtanValue.hi = q11EdgeS003G031082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082P05_exact : edge (q11EdgeS003G031082X - pinnedEdge 5) q11EdgeS003G031082Y = q11EdgeS003G031082P05 := by
  rw [q11EdgeS003G031082P05U_exact]
  exact q11EdgeS003G031082P05AtU_exact

end Li2Lean.P0.Q11Data
end
