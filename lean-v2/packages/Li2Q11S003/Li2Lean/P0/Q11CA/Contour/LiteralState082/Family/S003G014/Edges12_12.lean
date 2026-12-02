/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G014.Coordinates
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
def q11EdgeS003G014082F03U : Rat := ((1190714583746951790789 : Rat) / 202816461802779805000)
def q11EdgeS003G014082F03LogArgument : Rat := ((1420755181415668184818891729736894025242521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082F03AtanArgument : Rat := ((1190714583746951790789 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082F03U_exact : q11EdgeS003G014082X + frequencyEdge 3 = q11EdgeS003G014082F03U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 2 + (7 : Int) * 202816461802779805000) * (202816461802779805000 : Int) = (1190714583746951790789 : Int) * 202816461802779805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G014082X + frequencyEdge 3) = N3.frac (1190714583746951790789) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082F03U = N3.frac (1190714583746951790789) (202816461802779805000) := rfl
  have hInt9 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1190714583746951790789 : Int) * 202816461802779805000 = (1190714583746951790789 : Int) * 202816461802779805000 := rfl
  have hBridge12 : (q11EdgeS003G014082X + frequencyEdge 3) = q11EdgeS003G014082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082F03LogArgument_exact : q11EdgeS003G014082F03U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082F03LogArgument := by
  have hBridge1 : q11EdgeS003G014082F03U = N3.frac (1190714583746951790789) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190714583746951790789 : Int) * (1190714583746951790789 : Int) * (41134517178198439669195625315838025000000 : Int) = (1417801219947676669738791729736894025242521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082F03U * q11EdgeS003G014082F03U) = N3.frac (1417801219947676669738791729736894025242521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03U ^ 2) = (q11EdgeS003G014082F03U * q11EdgeS003G014082F03U) := pow_two q11EdgeS003G014082F03U
  have hBridge8 : (q11EdgeS003G014082F03U ^ 2) = N3.frac (1417801219947676669738791729736894025242521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt10 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10870071698000000 : Int) * (10870071698000000 : Int) * (1645380687127937586767825012633521 : Int) = (118158458719660603204000000000000 : Int) * 40563292360555961 * 40563292360555961 := rfl
  have hBridge14 : (q11EdgeS003G014082Y * q11EdgeS003G014082Y) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G014082Y ^ 2) = (q11EdgeS003G014082Y * q11EdgeS003G014082Y) := pow_two q11EdgeS003G014082Y
  have hBridge16 : (q11EdgeS003G014082Y ^ 2) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := hBridge15.trans hBridge14
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1417801219947676669738791729736894025242521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (1420755181415668184818891729736894025242521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082F03U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (1420755181415668184818891729736894025242521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082F03LogArgument = N3.frac (1420755181415668184818891729736894025242521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1420755181415668184818891729736894025242521 : Int) * 41134517178198439669195625315838025000000 = (1420755181415668184818891729736894025242521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082F03U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082F03AtanArgument_exact : q11EdgeS003G014082F03U / q11EdgeS003G014082Y = q11EdgeS003G014082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G014082F03U = N3.frac (1190714583746951790789) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1190714583746951790789 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (1190714583746951790789 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082F03U / q11EdgeS003G014082Y) = N3.frac (1190714583746951790789) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082F03AtanArgument = N3.frac (1190714583746951790789) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1190714583746951790789 : Int) * 54350358490000000000 = (1190714583746951790789 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082F03U / q11EdgeS003G014082Y) = q11EdgeS003G014082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082F03LogK : Int := 5
def q11EdgeS003G014082F03LogDown : Rat := ((593379716929 : Rat) / 549755813888)
def q11EdgeS003G014082F03LogUp : Rat := ((1186759433859 : Rat) / 1099511627776)
def q11EdgeS003G014082F03LogY : Rat := ((43623903041 : Rat) / 1143135530817)
theorem q11EdgeS003G014082F03LogK_exact : logRed q11EdgeS003G014082F03LogArgument = q11EdgeS003G014082F03LogK := by
  have hBridge1 : q11EdgeS003G014082F03LogArgument = N3.frac (1420755181415668184818891729736894025242521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1164509385150030699044300623059584340119 : Int) * 1420755181415668184818891729736894025242521 + (40221275372984483258554842871469941129629 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082F03LogArgument.num = (1420755181415668184818891729736894025242521 : Int) ∧ q11EdgeS003G014082F03LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (-1164509385150030699044300623059584340119) (40221275372984483258554842871469941129629) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1420755181415668184818891729736894025242521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1420755181415668184818891729736894025242521 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1420755181415668184818891729736894025242521 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 41134517178198439669195625315838025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (41134517178198439669195625315838025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 41134517178198439669195625315838025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2632609099404700138828520020213633600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1420755181415668184818891729736894025242521 : Int) * 1 * (2632609099404700138828520020213633600000000 : Int) = (1420755181415668184818891729736894025242521 : Int) * 41134517178198439669195625315838025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082F03LogArgument / pow2z (6 : Int)) = N3.frac (1420755181415668184818891729736894025242521) (2632609099404700138828520020213633600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2632609099404700138828520020213633600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2632609099404700138828520020213633599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1420755181415668184818891729736894025242521 : Int) * 3 ≤ (4 : Int) * 2632609099404700138828520020213633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6268170853371796000857404891643852324272437 rfl
  have hBridge42 : (q11EdgeS003G014082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2632609099404700138828520020213633600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2632609099404700138828520020213633599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1420755181415668184818891729736894025242521 : Int) * 3 < (2 : Int) * 2632609099404700138828520020213633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002952654562395723200364851216585124272436 rfl
  have hBridge46 : (q11EdgeS003G014082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS003G014082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1420755181415668184818891729736894025242521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G014082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS003G014082F03LogDown_exact : rdn (q11EdgeS003G014082F03LogArgument / pow2z q11EdgeS003G014082F03LogK) = q11EdgeS003G014082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G014082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F03LogArgument = N3.frac (1420755181415668184818891729736894025242521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1316304549702350069414260010106816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1420755181415668184818891729736894025242521 : Int) * 1 * (1316304549702350069414260010106816800000000 : Int) = (1420755181415668184818891729736894025242521 : Int) * 41134517178198439669195625315838025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F03LogArgument / pow2z q11EdgeS003G014082F03LogK) = N3.frac (1420755181415668184818891729736894025242521) (1316304549702350069414260010106816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1316304549702350069414260010106816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1186759433858 : Int) * 1316304549702350069414260010106816800000000 ≤ (1420755181415668184818891729736894025242521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56919170720646252941350222289883479863296 rfl
  have hInt18 : (1420755181415668184818891729736894025242521 : Int) * 1099511627776 < ((1186759433858 : Int)+1) * 1316304549702350069414260010106816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1259385378981703816472909787816933320136703 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082F03LogArgument / pow2z q11EdgeS003G014082F03LogK)) = N3.frac (1186759433858) 1099511627776 := root129_rdn_cert (1186759433858 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082F03LogDown = N3.frac (593379716929) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1186759433858 : Int) * 549755813888 = (593379716929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082F03LogArgument / pow2z q11EdgeS003G014082F03LogK)) = q11EdgeS003G014082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082F03LogUp_exact : rup (q11EdgeS003G014082F03LogArgument / pow2z q11EdgeS003G014082F03LogK) = q11EdgeS003G014082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G014082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G014082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F03LogArgument = N3.frac (1420755181415668184818891729736894025242521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1316304549702350069414260010106816800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1420755181415668184818891729736894025242521 : Int) * 1 * (1316304549702350069414260010106816800000000 : Int) = (1420755181415668184818891729736894025242521 : Int) * 41134517178198439669195625315838025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F03LogArgument / pow2z q11EdgeS003G014082F03LogK) = N3.frac (1420755181415668184818891729736894025242521) (1316304549702350069414260010106816800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1316304549702350069414260010106816800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1186759433859 : Int)-1) * 1316304549702350069414260010106816800000000 < (1420755181415668184818891729736894025242521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56919170720646252941350222289883479863295 rfl
  have hInt18 : (1420755181415668184818891729736894025242521 : Int) * 1099511627776 ≤ (1186759433859 : Int) * 1316304549702350069414260010106816800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1259385378981703816472909787816933320136704 rfl
  have hBridge19 : (rup (q11EdgeS003G014082F03LogArgument / pow2z q11EdgeS003G014082F03LogK)) = N3.frac (1186759433859) 1099511627776 := root129_rup_cert (1186759433859 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082F03LogUp = N3.frac (1186759433859) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1186759433859 : Int) * 1099511627776 = (1186759433859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082F03LogArgument / pow2z q11EdgeS003G014082F03LogK)) = q11EdgeS003G014082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082F03LogY_exact : logCoordinate q11EdgeS003G014082F03LogDown = q11EdgeS003G014082F03LogY := by
  have hBridge1 : q11EdgeS003G014082F03LogDown = N3.frac (593379716929) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((593379716929 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (43623903041 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082F03LogDown - (1 : Rat)) = N3.frac (43623903041) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((593379716929 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1143135530817 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082F03LogDown + (1 : Rat)) = N3.frac (1143135530817) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43623903041 : Int) * 549755813888 * (1143135530817 : Int) = (43623903041 : Int) * 549755813888 * (1143135530817 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082F03LogDown - (1 : Rat)) / (q11EdgeS003G014082F03LogDown + (1 : Rat))) = N3.frac (43623903041) (1143135530817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082F03LogDown = ((q11EdgeS003G014082F03LogDown - (1 : Rat)) / (q11EdgeS003G014082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082F03LogDown = N3.frac (43623903041) (1143135530817) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt23 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43623903041 : Int) * 1143135530817 = (43623903041 : Int) * 1143135530817 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082F03LogDown = q11EdgeS003G014082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082F03LogH0 : Rat := ((23297449129884716188727955042760123001025695740129832013428570549353959788413068947627062633045984382957023721797697504756 : Rat) / 23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855)
def q11EdgeS003G014082F03LogH1 : Rat := ((5945117246366034967243775138847691286839575609650429911941183941444910825724029937609448545181621 : Rat) / 17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695)
def q11EdgeS003G014082F03LogH2 : Rat := ((2730162875133707902955302646768054337416254602596609849222255792389993376 : Rat) / 13636613199867803721299059714947217840903142868445180598125779662588568255)
def q11EdgeS003G014082F03LogH3 : Rat := ((298493759708538686572366816729041745372589326345 : Rat) / 2087089486368314524623260494052035661080544486259)
def q11EdgeS003G014082F03LogH4 : Rat := ((177672526718860284506068 : Rat) / 1597149695553211991506931)
def q11EdgeS003G014082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082F03LogP1 : Rat := ((1903044916530569047681 : Rat) / 1306758841816264356687489)
def q11EdgeS003G014082F03LogP2 : Rat := ((3621579954332840513834080793949123251477761 : Rat) / 1707618670664984611055394949678938268156809125121)
def q11EdgeS003G014082F03LogP3 : Rat := ((6892029321902122539161749783586725519269741268814525929720122241 : Rat) / 2231445796342004245303482498809544737602332469381938643329673035696311169)
def q11EdgeS003G014082F03LogP4 : Rat := ((13115841365625459181671916178414433455232957957484959757058239579984663148270277573121 : Rat) / 2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641)
def q11EdgeS003G014082F03LogP5 : Rat := ((24960035236874886718741226870257742664165197083521593661641783932782787854295110084600073777204340812982401 : Rat) / 3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449)
def q11EdgeS003G014082F03LogP6 : Rat := ((47500068173958631023889325615953876422302092362276688615472951693309497198597388678240110238054957964991112692206749819982862081 : Rat) / 4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561)
theorem q11EdgeS003G014082F03LogH6_exact : hsum (q11EdgeS003G014082F03LogY ^ 2) 6 0 = q11EdgeS003G014082F03LogH6 := by
  have hBridge1 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt2 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge6 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge8 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082F03LogH5_exact : hsum (q11EdgeS003G014082F03LogY ^ 2) 5 1 = q11EdgeS003G014082F03LogH5 := by
  have hBridge1 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt2 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge6 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge8 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1903044916530569047681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1306758841816264356687489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH6)) = q11EdgeS003G014082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 5 0 q11EdgeS003G014082F03LogH6 q11EdgeS003G014082F03LogH5 q11EdgeS003G014082F03LogH6_exact hBridge32
theorem q11EdgeS003G014082F03LogH4_exact : hsum (q11EdgeS003G014082F03LogY ^ 2) 4 2 = q11EdgeS003G014082F03LogH4 := by
  have hBridge1 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt2 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge6 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge8 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F03LogH4 = N3.frac (177672526718860284506068) (1597149695553211991506931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14374347259978907923562379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1903044916530569047681 : Int) * (1 : Int) * (14374347259978907923562379 : Int) = (1903044916530569047681 : Int) * 1306758841816264356687489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH5) = N3.frac (1903044916530569047681) (14374347259978907923562379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14374347259978907923562379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1597149695553211991506931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14374347259978907923562379 + (1903044916530569047681 : Int) * 9) * (1597149695553211991506931 : Int) = (177672526718860284506068 : Int) * 9 * 14374347259978907923562379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH5)) = N3.frac (177672526718860284506068) (1597149695553211991506931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1597149695553211991506931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1597149695553211991506931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177672526718860284506068 : Int) * 1597149695553211991506931 = (177672526718860284506068 : Int) * 1597149695553211991506931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH5)) = q11EdgeS003G014082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 4 1 q11EdgeS003G014082F03LogH5 q11EdgeS003G014082F03LogH4 q11EdgeS003G014082F03LogH5_exact hBridge32
theorem q11EdgeS003G014082F03LogH3_exact : hsum (q11EdgeS003G014082F03LogY ^ 2) 3 3 = q11EdgeS003G014082F03LogH3 := by
  have hBridge1 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt2 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge6 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge8 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F03LogH3 = N3.frac (298493759708538686572366816729041745372589326345) (2087089486368314524623260494052035661080544486259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F03LogH4 = N3.frac (177672526718860284506068) (1597149695553211991506931) := rfl
  have hInt19 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1597149695553211991506931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2087089486368314524623260494052035661080544486259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1903044916530569047681 : Int) * (177672526718860284506068 : Int) * (2087089486368314524623260494052035661080544486259 : Int) = (338118798779468769043889007322365218225828308 : Int) * 1306758841816264356687489 * 1597149695553211991506931 := rfl
  have hBridge23 : ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH4) = N3.frac (338118798779468769043889007322365218225828308) (2087089486368314524623260494052035661080544486259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2087089486368314524623260494052035661080544486259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2087089486368314524623260494052035661080544486259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2087089486368314524623260494052035661080544486259 + (338118798779468769043889007322365218225828308 : Int) * 7) * (2087089486368314524623260494052035661080544486259 : Int) = (298493759708538686572366816729041745372589326345 : Int) * 7 * 2087089486368314524623260494052035661080544486259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH4)) = N3.frac (298493759708538686572366816729041745372589326345) (2087089486368314524623260494052035661080544486259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2087089486368314524623260494052035661080544486259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2087089486368314524623260494052035661080544486259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (298493759708538686572366816729041745372589326345 : Int) * 2087089486368314524623260494052035661080544486259 = (298493759708538686572366816729041745372589326345 : Int) * 2087089486368314524623260494052035661080544486259 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH4)) = q11EdgeS003G014082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 3 2 q11EdgeS003G014082F03LogH4 q11EdgeS003G014082F03LogH3 q11EdgeS003G014082F03LogH4_exact hBridge32
theorem q11EdgeS003G014082F03LogH2_exact : hsum (q11EdgeS003G014082F03LogY ^ 2) 2 4 = q11EdgeS003G014082F03LogH2 := by
  have hBridge1 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt2 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge6 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge8 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F03LogH2 = N3.frac (2730162875133707902955302646768054337416254602596609849222255792389993376) (13636613199867803721299059714947217840903142868445180598125779662588568255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F03LogH3 = N3.frac (298493759708538686572366816729041745372589326345) (2087089486368314524623260494052035661080544486259) := rfl
  have hInt19 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2087089486368314524623260494052035661080544486259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2727322639973560744259811942989443568180628573689036119625155932517713651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1903044916530569047681 : Int) * (298493759708538686572366816729041745372589326345 : Int) * (2727322639973560744259811942989443568180628573689036119625155932517713651 : Int) = (568047032029431739098140755722153847125205781514745919419971974455945 : Int) * 1306758841816264356687489 * 2087089486368314524623260494052035661080544486259 := rfl
  have hBridge23 : ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH3) = N3.frac (568047032029431739098140755722153847125205781514745919419971974455945) (2727322639973560744259811942989443568180628573689036119625155932517713651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2727322639973560744259811942989443568180628573689036119625155932517713651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13636613199867803721299059714947217840903142868445180598125779662588568255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2727322639973560744259811942989443568180628573689036119625155932517713651 + (568047032029431739098140755722153847125205781514745919419971974455945 : Int) * 5) * (13636613199867803721299059714947217840903142868445180598125779662588568255 : Int) = (2730162875133707902955302646768054337416254602596609849222255792389993376 : Int) * 5 * 2727322639973560744259811942989443568180628573689036119625155932517713651 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH3)) = N3.frac (2730162875133707902955302646768054337416254602596609849222255792389993376) (13636613199867803721299059714947217840903142868445180598125779662588568255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13636613199867803721299059714947217840903142868445180598125779662588568255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13636613199867803721299059714947217840903142868445180598125779662588568255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2730162875133707902955302646768054337416254602596609849222255792389993376 : Int) * 13636613199867803721299059714947217840903142868445180598125779662588568255 = (2730162875133707902955302646768054337416254602596609849222255792389993376 : Int) * 13636613199867803721299059714947217840903142868445180598125779662588568255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH3)) = q11EdgeS003G014082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 2 3 q11EdgeS003G014082F03LogH3 q11EdgeS003G014082F03LogH2 q11EdgeS003G014082F03LogH3_exact hBridge32
theorem q11EdgeS003G014082F03LogH1_exact : hsum (q11EdgeS003G014082F03LogY ^ 2) 1 5 = q11EdgeS003G014082F03LogH1 := by
  have hBridge1 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt2 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge6 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge8 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F03LogH1 = N3.frac (5945117246366034967243775138847691286839575609650429911941183941444910825724029937609448545181621) (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F03LogH2 = N3.frac (2730162875133707902955302646768054337416254602596609849222255792389993376) (13636613199867803721299059714947217840903142868445180598125779662588568255) := rfl
  have hInt19 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13636613199867803721299059714947217840903142868445180598125779662588568255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1903044916530569047681 : Int) * (2730162875133707902955302646768054337416254602596609849222255792389993376 : Int) * (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 : Int) = (5195622580823685561621822394786708128836617219529282422987456837260285637749421248458218161056 : Int) * 1306758841816264356687489 * 13636613199867803721299059714947217840903142868445180598125779662588568255 := rfl
  have hBridge23 : ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH2) = N3.frac (5195622580823685561621822394786708128836617219529282422987456837260285637749421248458218161056) (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 + (5195622580823685561621822394786708128836617219529282422987456837260285637749421248458218161056 : Int) * 3) * (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 : Int) = (5945117246366034967243775138847691286839575609650429911941183941444910825724029937609448545181621 : Int) * 3 * 17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH2)) = N3.frac (5945117246366034967243775138847691286839575609650429911941183941444910825724029937609448545181621) (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5945117246366034967243775138847691286839575609650429911941183941444910825724029937609448545181621 : Int) * 17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 = (5945117246366034967243775138847691286839575609650429911941183941444910825724029937609448545181621 : Int) * 17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH2)) = q11EdgeS003G014082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 1 4 q11EdgeS003G014082F03LogH2 q11EdgeS003G014082F03LogH1 q11EdgeS003G014082F03LogH2_exact hBridge32
theorem q11EdgeS003G014082F03LogH0_exact : hsum (q11EdgeS003G014082F03LogY ^ 2) 0 6 = q11EdgeS003G014082F03LogH0 := by
  have hBridge1 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt2 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge6 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge8 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F03LogH0 = N3.frac (23297449129884716188727955042760123001025695740129832013428570549353959788413068947627062633045984382957023721797697504756) (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F03LogH1 = N3.frac (5945117246366034967243775138847691286839575609650429911941183941444910825724029937609448545181621) (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695) := rfl
  have hInt19 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1903044916530569047681 : Int) * (5945117246366034967243775138847691286839575609650429911941183941444910825724029937609448545181621 : Int) * (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 : Int) = (11313825153875097515247809041145768806551275185306806220568421382478449894863553595727824168786459101013419555153870901 : Int) * 1306758841816264356687489 * 17819764871355633845046459949358713736132216977292701888554589453822951620258841549082970981061695 := rfl
  have hBridge23 : ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH1) = N3.frac (11313825153875097515247809041145768806551275185306806220568421382478449894863553595727824168786459101013419555153870901) (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 + (11313825153875097515247809041145768806551275185306806220568421382478449894863553595727824168786459101013419555153870901 : Int) * 1) * (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 : Int) = (23297449129884716188727955042760123001025695740129832013428570549353959788413068947627062633045984382957023721797697504756 : Int) * 1 * 23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH1)) = N3.frac (23297449129884716188727955042760123001025695740129832013428570549353959788413068947627062633045984382957023721797697504756) (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23297449129884716188727955042760123001025695740129832013428570549353959788413068947627062633045984382957023721797697504756 : Int) * 23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 = (23297449129884716188727955042760123001025695740129832013428570549353959788413068947627062633045984382957023721797697504756 : Int) * 23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082F03LogY ^ 2) * q11EdgeS003G014082F03LogH1)) = q11EdgeS003G014082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 0 5 q11EdgeS003G014082F03LogH1 q11EdgeS003G014082F03LogH0 q11EdgeS003G014082F03LogH1_exact hBridge32
theorem q11EdgeS003G014082F03LogP0_exact : (q11EdgeS003G014082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082F03LogP0 := by
  have hBridge1 : q11EdgeS003G014082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082F03LogP1_exact : (q11EdgeS003G014082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082F03LogP1 := by
  have hBridge1 : q11EdgeS003G014082F03LogP1 = N3.frac (1903044916530569047681) (1306758841816264356687489) := rfl
  have hBridge2 : q11EdgeS003G014082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt4 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge8 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge10 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1903044916530569047681 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1 * 1306758841816264356687489 := rfl
  have hBridge15 : (q11EdgeS003G014082F03LogP0 * (q11EdgeS003G014082F03LogY ^ 2)) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1903044916530569047681 : Int) * 1306758841816264356687489 = (1903044916530569047681 : Int) * 1306758841816264356687489 := rfl
  have hBridge19 : (q11EdgeS003G014082F03LogP0 * (q11EdgeS003G014082F03LogY ^ 2)) = q11EdgeS003G014082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 0 q11EdgeS003G014082F03LogP0 q11EdgeS003G014082F03LogP1 q11EdgeS003G014082F03LogP0_exact hBridge19
theorem q11EdgeS003G014082F03LogP2_exact : (q11EdgeS003G014082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082F03LogP2 := by
  have hBridge1 : q11EdgeS003G014082F03LogP2 = N3.frac (3621579954332840513834080793949123251477761) (1707618670664984611055394949678938268156809125121) := rfl
  have hBridge2 : q11EdgeS003G014082F03LogP1 = N3.frac (1903044916530569047681) (1306758841816264356687489) := rfl
  have hBridge3 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt4 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge8 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge10 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge9.trans hBridge8
  have hInt11 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1707618670664984611055394949678938268156809125121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1903044916530569047681 : Int) * (1903044916530569047681 : Int) * (1707618670664984611055394949678938268156809125121 : Int) = (3621579954332840513834080793949123251477761 : Int) * 1306758841816264356687489 * 1306758841816264356687489 := rfl
  have hBridge15 : (q11EdgeS003G014082F03LogP1 * (q11EdgeS003G014082F03LogY ^ 2)) = N3.frac (3621579954332840513834080793949123251477761) (1707618670664984611055394949678938268156809125121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1707618670664984611055394949678938268156809125121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1707618670664984611055394949678938268156809125121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3621579954332840513834080793949123251477761 : Int) * 1707618670664984611055394949678938268156809125121 = (3621579954332840513834080793949123251477761 : Int) * 1707618670664984611055394949678938268156809125121 := rfl
  have hBridge19 : (q11EdgeS003G014082F03LogP1 * (q11EdgeS003G014082F03LogY ^ 2)) = q11EdgeS003G014082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 1 q11EdgeS003G014082F03LogP1 q11EdgeS003G014082F03LogP2 q11EdgeS003G014082F03LogP1_exact hBridge19
theorem q11EdgeS003G014082F03LogP3_exact : (q11EdgeS003G014082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082F03LogP3 := by
  have hBridge1 : q11EdgeS003G014082F03LogP3 = N3.frac (6892029321902122539161749783586725519269741268814525929720122241) (2231445796342004245303482498809544737602332469381938643329673035696311169) := rfl
  have hBridge2 : q11EdgeS003G014082F03LogP2 = N3.frac (3621579954332840513834080793949123251477761) (1707618670664984611055394949678938268156809125121) := rfl
  have hBridge3 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt4 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge8 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge10 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge9.trans hBridge8
  have hInt11 : (1707618670664984611055394949678938268156809125121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2231445796342004245303482498809544737602332469381938643329673035696311169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3621579954332840513834080793949123251477761 : Int) * (1903044916530569047681 : Int) * (2231445796342004245303482498809544737602332469381938643329673035696311169 : Int) = (6892029321902122539161749783586725519269741268814525929720122241 : Int) * 1707618670664984611055394949678938268156809125121 * 1306758841816264356687489 := rfl
  have hBridge15 : (q11EdgeS003G014082F03LogP2 * (q11EdgeS003G014082F03LogY ^ 2)) = N3.frac (6892029321902122539161749783586725519269741268814525929720122241) (2231445796342004245303482498809544737602332469381938643329673035696311169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2231445796342004245303482498809544737602332469381938643329673035696311169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2231445796342004245303482498809544737602332469381938643329673035696311169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6892029321902122539161749783586725519269741268814525929720122241 : Int) * 2231445796342004245303482498809544737602332469381938643329673035696311169 = (6892029321902122539161749783586725519269741268814525929720122241 : Int) * 2231445796342004245303482498809544737602332469381938643329673035696311169 := rfl
  have hBridge19 : (q11EdgeS003G014082F03LogP2 * (q11EdgeS003G014082F03LogY ^ 2)) = q11EdgeS003G014082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 2 q11EdgeS003G014082F03LogP2 q11EdgeS003G014082F03LogP3 q11EdgeS003G014082F03LogP2_exact hBridge19
theorem q11EdgeS003G014082F03LogP4_exact : (q11EdgeS003G014082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082F03LogP4 := by
  have hBridge1 : q11EdgeS003G014082F03LogP4 = N3.frac (13115841365625459181671916178414433455232957957484959757058239579984663148270277573121) (2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641) := rfl
  have hBridge2 : q11EdgeS003G014082F03LogP3 = N3.frac (6892029321902122539161749783586725519269741268814525929720122241) (2231445796342004245303482498809544737602332469381938643329673035696311169) := rfl
  have hBridge3 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt4 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge8 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge10 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge9.trans hBridge8
  have hInt11 : (2231445796342004245303482498809544737602332469381938643329673035696311169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6892029321902122539161749783586725519269741268814525929720122241 : Int) * (1903044916530569047681 : Int) * (2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641 : Int) = (13115841365625459181671916178414433455232957957484959757058239579984663148270277573121 : Int) * 2231445796342004245303482498809544737602332469381938643329673035696311169 * 1306758841816264356687489 := rfl
  have hBridge15 : (q11EdgeS003G014082F03LogP3 * (q11EdgeS003G014082F03LogY ^ 2)) = N3.frac (13115841365625459181671916178414433455232957957484959757058239579984663148270277573121) (2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13115841365625459181671916178414433455232957957484959757058239579984663148270277573121 : Int) * 2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641 = (13115841365625459181671916178414433455232957957484959757058239579984663148270277573121 : Int) * 2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641 := rfl
  have hBridge19 : (q11EdgeS003G014082F03LogP3 * (q11EdgeS003G014082F03LogY ^ 2)) = q11EdgeS003G014082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 3 q11EdgeS003G014082F03LogP3 q11EdgeS003G014082F03LogP4 q11EdgeS003G014082F03LogP3_exact hBridge19
theorem q11EdgeS003G014082F03LogP5_exact : (q11EdgeS003G014082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082F03LogP5 := by
  have hBridge1 : q11EdgeS003G014082F03LogP5 = N3.frac (24960035236874886718741226870257742664165197083521593661641783932782787854295110084600073777204340812982401) (3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449) := rfl
  have hBridge2 : q11EdgeS003G014082F03LogP4 = N3.frac (13115841365625459181671916178414433455232957957484959757058239579984663148270277573121) (2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641) := rfl
  have hBridge3 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt4 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge8 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge10 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge9.trans hBridge8
  have hInt11 : (2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13115841365625459181671916178414433455232957957484959757058239579984663148270277573121 : Int) * (1903044916530569047681 : Int) * (3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449 : Int) = (24960035236874886718741226870257742664165197083521593661641783932782787854295110084600073777204340812982401 : Int) * 2915961524403649174643966173531425884094362778102442127218023728807392083315083162577213433264641 * 1306758841816264356687489 := rfl
  have hBridge15 : (q11EdgeS003G014082F03LogP4 * (q11EdgeS003G014082F03LogY ^ 2)) = N3.frac (24960035236874886718741226870257742664165197083521593661641783932782787854295110084600073777204340812982401) (3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24960035236874886718741226870257742664165197083521593661641783932782787854295110084600073777204340812982401 : Int) * 3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449 = (24960035236874886718741226870257742664165197083521593661641783932782787854295110084600073777204340812982401 : Int) * 3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449 := rfl
  have hBridge19 : (q11EdgeS003G014082F03LogP4 * (q11EdgeS003G014082F03LogY ^ 2)) = q11EdgeS003G014082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 4 q11EdgeS003G014082F03LogP4 q11EdgeS003G014082F03LogP5 q11EdgeS003G014082F03LogP4_exact hBridge19
theorem q11EdgeS003G014082F03LogP6_exact : (q11EdgeS003G014082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082F03LogP6 := by
  have hBridge1 : q11EdgeS003G014082F03LogP6 = N3.frac (47500068173958631023889325615953876422302092362276688615472951693309497198597388678240110238054957964991112692206749819982862081) (4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561) := rfl
  have hBridge2 : q11EdgeS003G014082F03LogP5 = N3.frac (24960035236874886718741226870257742664165197083521593661641783932782787854295110084600073777204340812982401) (3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449) := rfl
  have hBridge3 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hInt4 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge8 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge10 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge9.trans hBridge8
  have hInt11 : (3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24960035236874886718741226870257742664165197083521593661641783932782787854295110084600073777204340812982401 : Int) * (1903044916530569047681 : Int) * (4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561 : Int) = (47500068173958631023889325615953876422302092362276688615472951693309497198597388678240110238054957964991112692206749819982862081 : Int) * 3810458504410501269471170274608559910726769094263649579361309439122606037212069973568763877816268751176438049457870776449 * 1306758841816264356687489 := rfl
  have hBridge15 : (q11EdgeS003G014082F03LogP5 * (q11EdgeS003G014082F03LogY ^ 2)) = N3.frac (47500068173958631023889325615953876422302092362276688615472951693309497198597388678240110238054957964991112692206749819982862081) (4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47500068173958631023889325615953876422302092362276688615472951693309497198597388678240110238054957964991112692206749819982862081 : Int) * 4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561 = (47500068173958631023889325615953876422302092362276688615472951693309497198597388678240110238054957964991112692206749819982862081 : Int) * 4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561 := rfl
  have hBridge19 : (q11EdgeS003G014082F03LogP5 * (q11EdgeS003G014082F03LogY ^ 2)) = q11EdgeS003G014082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03LogY ^ 2) 5 q11EdgeS003G014082F03LogP5 q11EdgeS003G014082F03LogP6 q11EdgeS003G014082F03LogP5_exact hBridge19
def q11EdgeS003G014082F03LogPositive : QI := ⟨((1947287992533 : Rat) / 549755813888), ((973643996267 : Rat) / 274877906944)⟩
theorem q11EdgeS003G014082F03LogPositive_exact : logPos q11EdgeS003G014082F03LogArgument q11EdgeS003G014082F03LogK = q11EdgeS003G014082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082F03LogArgument q11EdgeS003G014082F03LogK q11EdgeS003G014082F03LogDown q11EdgeS003G014082F03LogUp q11EdgeS003G014082F03LogY q11EdgeS003G014082F03LogH0 q11EdgeS003G014082F03LogP6 q11EdgeS003G014082F03LogPositive
    q11EdgeS003G014082F03LogDown_exact q11EdgeS003G014082F03LogUp_exact q11EdgeS003G014082F03LogY_exact q11EdgeS003G014082F03LogH0_exact q11EdgeS003G014082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F03LogDown = N3.frac (593379716929) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G014082F03LogUp = N3.frac (1186759433859) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082F03LogY = N3.frac (43623903041) (1143135530817) := rfl
  have hBridge7 : q11EdgeS003G014082F03LogH0 = N3.frac (23297449129884716188727955042760123001025695740129832013428570549353959788413068947627062633045984382957023721797697504756) (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855) := rfl
  have hBridge8 : q11EdgeS003G014082F03LogP6 = N3.frac (47500068173958631023889325615953876422302092362276688615472951693309497198597388678240110238054957964991112692206749819982862081) (4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (593379716929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593379716928 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1143135530817 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1143135530816 rfl
  have hInt15 : (0 : Int) * 1143135530817 ≤ (43623903041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43623903041 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G014082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43623903041 : Int) * (23297449129884716188727955042760123001025695740129832013428570549353959788413068947627062633045984382957023721797697504756 : Int) * (26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535 : Int) = (1016325661944720674524871367911574614817978894516990524505425771624245246999144595028530887331632185216517415709639714164523380362996 : Int) * 1143135530817 * 23286135304730841091212707233718977232219144464944525207208002127971481338518205394031334808877197923856010302242543633855 := rfl
  have hBridge21 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogH0) = N3.frac (1016325661944720674524871367911574614817978894516990524505425771624245246999144595028530887331632185216517415709639714164523380362996) (26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1016325661944720674524871367911574614817978894516990524505425771624245246999144595028530887331632185216517415709639714164523380362996 : Int) * (26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535 : Int) = (2032651323889441349049742735823149229635957789033981049010851543248490493998289190057061774663264370433034831419279428329046760725992 : Int) * 1 * 26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogH0)) = N3.frac (2032651323889441349049742735823149229635957789033981049010851543248490493998289190057061774663264370433034831419279428329046760725992) (26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5692072296340157069735993762520959673890039969018870544691358542254401310086507955451132217101207543555610541947955532156869495548329542645578633824990070337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43623903041 : Int) * (47500068173958631023889325615953876422302092362276688615472951693309497198597388678240110238054957964991112692206749819982862081 : Int) * (5692072296340157069735993762520959673890039969018870544691358542254401310086507955451132217101207543555610541947955532156869495548329542645578633824990070337 : Int) = (2072138368461661240931242495385249507774602447223384910175940577027010274196073604895337715542060914694102972511531730472676579703219488321 : Int) * 1143135530817 * 4979350342012401486910184436061871849637540937831754383911779218863469048394509916871202153096785806732414780115856128452428592262105074074146561 := rfl
  have hBridge31 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) = N3.frac (2072138368461661240931242495385249507774602447223384910175940577027010274196073604895337715542060914694102972511531730472676579703219488321) (5692072296340157069735993762520959673890039969018870544691358542254401310086507955451132217101207543555610541947955532156869495548329542645578633824990070337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1143135530817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43623903041 : Int) * (43623903041 : Int) * (1306758841816264356687489 : Int) = (1903044916530569047681 : Int) * 1143135530817 * 1143135530817 := rfl
  have hBridge36 : (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) = N3.frac (1903044916530569047681) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G014082F03LogY ^ 2) = (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogY) := pow_two q11EdgeS003G014082F03LogY
  have hBridge38 : (q11EdgeS003G014082F03LogY ^ 2) = N3.frac (1903044916530569047681) (1306758841816264356687489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1306758841816264356687489 - (1903044916530569047681 : Int) * 1) * (1306758841816264356687489 : Int) = (1304855796899733787639808 : Int) * 1 * 1306758841816264356687489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2)) = N3.frac (1304855796899733787639808) (1306758841816264356687489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5692072296340157069735993762520959673890039969018870544691358542254401310086507955451132217101207543555610541947955532156869495548329542645578633824990070337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1306758841816264356687489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5683782879118369730873867245736625035095708859206571623628667182573517885197195409309545953821326654027767249223115790391232723713625738051009029116016984064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1304855796899733787639808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2072138368461661240931242495385249507774602447223384910175940577027010274196073604895337715542060914694102972511531730472676579703219488321 : Int) * 1306758841816264356687489 * (5683782879118369730873867245736625035095708859206571623628667182573517885197195409309545953821326654027767249223115790391232723713625738051009029116016984064 : Int) = (2072138368461661240931242495385249507774602447223384910175940577027010274196073604895337715542060914694102972511531730472676579703219488321 : Int) * 5692072296340157069735993762520959673890039969018870544691358542254401310086507955451132217101207543555610541947955532156869495548329542645578633824990070337 * (1304855796899733787639808 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) / ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2))) = N3.frac (2072138368461661240931242495385249507774602447223384910175940577027010274196073604895337715542060914694102972511531730472676579703219488321) (5683782879118369730873867245736625035095708859206571623628667182573517885197195409309545953821326654027767249223115790391232723713625738051009029116016984064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5683782879118369730873867245736625035095708859206571623628667182573517885197195409309545953821326654027767249223115790391232723713625738051009029116016984064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2841891439559184865436933622868312517547854429603285811814333591286758942598597704654772976910663327013883624611557895195616361856812869025504514558008492032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2072138368461661240931242495385249507774602447223384910175940577027010274196073604895337715542060914694102972511531730472676579703219488321 : Int) * (2841891439559184865436933622868312517547854429603285811814333591286758942598597704654772976910663327013883624611557895195616361856812869025504514558008492032 : Int) = (2072138368461661240931242495385249507774602447223384910175940577027010274196073604895337715542060914694102972511531730472676579703219488321 : Int) * 1 * 5683782879118369730873867245736625035095708859206571623628667182573517885197195409309545953821326654027767249223115790391232723713625738051009029116016984064 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) / ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2)))) = N3.frac (2072138368461661240931242495385249507774602447223384910175940577027010274196073604895337715542060914694102972511531730472676579703219488321) (2841891439559184865436933622868312517547854429603285811814333591286758942598597704654772976910663327013883624611557895195616361856812869025504514558008492032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G014082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G014082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G014082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G014082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1186759433859 : Int) * 549755813888 - (593379716929 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G014082F03LogUp - q11EdgeS003G014082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1186759433858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (593379716929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1186759433858 : Int) = (1 : Int) * 1099511627776 * (593379716929 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G014082F03LogUp - q11EdgeS003G014082F03LogDown) / q11EdgeS003G014082F03LogDown) = N3.frac (1) (1186759433858) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2841891439559184865436933622868312517547854429603285811814333591286758942598597704654772976910663327013883624611557895195616361856812869025504514558008492032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2032651323889441349049742735823149229635957789033981049010851543248490493998289190057061774663264370433034831419279428329046760725992 : Int) * 2841891439559184865436933622868312517547854429603285811814333591286758942598597704654772976910663327013883624611557895195616361856812869025504514558008492032 - (2072138368461661240931242495385249507774602447223384910175940577027010274196073604895337715542060914694102972511531730472676579703219488321 : Int) * 26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535) * (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 : Int) = (11935425883738751355499188746158293795255269848812923208264490815674435987856658073015799439651952370188056396320009189640664250134042009464068922525185845257 : Int) * 26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535 * 2841891439559184865436933622868312517547854429603285811814333591286758942598597704654772976910663327013883624611557895195616361856812869025504514558008492032 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) / ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2))))) = N3.frac (11935425883738751355499188746158293795255269848812923208264490815674435987856658073015799439651952370188056396320009189640664250134042009464068922525185845257) (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G014082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11935425883738751355499188746158293795255269848812923208264490815674435987856658073015799439651952370188056396320009189640664250134042009464068922525185845257 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760) * (2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000 : Int) = (10559919577606380180619984723541016475487104975078424118533325611029842339588258966154550188219868972440230069686804176273538960492263031082166999450290260560276448291726117 : Int) * 156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) / ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2))))) + ((q11EdgeS003G014082F03LogK : Rat) * L2.lo)) = N3.frac (10559919577606380180619984723541016475487104975078424118533325611029842339588258966154550188219868972440230069686804176273538960492263031082166999450290260560276448291726117) (2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2841891439559184865436933622868312517547854429603285811814333591286758942598597704654772976910663327013883624611557895195616361856812869025504514558008492032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2032651323889441349049742735823149229635957789033981049010851543248490493998289190057061774663264370433034831419279428329046760725992 : Int) * 2841891439559184865436933622868312517547854429603285811814333591286758942598597704654772976910663327013883624611557895195616361856812869025504514558008492032 + (2072138368461661240931242495385249507774602447223384910175940577027010274196073604895337715542060914694102972511531730472676579703219488321 : Int) * 26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535) * (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 : Int) = (11935425883738751583434409276941030297691944341190369063470760010246776107210121545986929601220048908675205105946709805991991226402532361458492689879329560567 : Int) * 26619208642249974082114313597872958719359169182803967271199756427088744883344818391324242560276884892454710684329850722367119517009535 * 2841891439559184865436933622868312517547854429603285811814333591286758942598597704654772976910663327013883624611557895195616361856812869025504514558008492032 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) / ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2))))) = N3.frac (11935425883738751583434409276941030297691944341190369063470760010246776107210121545986929601220048908675205105946709805991991226402532361458492689879329560567) (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1186759433858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11935425883738751583434409276941030297691944341190369063470760010246776107210121545986929601220048908675205105946709805991991226402532361458492689879329560567 : Int) * 1186759433858 + (1 : Int) * 156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760) * (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 : Int) = (11935425883870458165843980838266567239634622366887860399593750956176979735861335332850658237474278997296676435720872383393981165188088686102526407243362359287 : Int) * 156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 * 1186759433858 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) / ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2))))) + ((q11EdgeS003G014082F03LogUp - q11EdgeS003G014082F03LogDown) / q11EdgeS003G014082F03LogDown)) = N3.frac (11935425883870458165843980838266567239634622366887860399593750956176979735861335332850658237474278997296676435720872383393981165188088686102526407243362359287) (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G014082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11935425883870458165843980838266567239634622366887860399593750956176979735861335332850658237474278997296676435720872383393981165188088686102526407243362359287 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760) * (2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000 : Int) = (10559919577608892288681323381644712331245285770068271743000315511783692272187395681041000335982872150004635179245888031114430510781840993915900595951236306493275367616666843 : Int) * 156304029175755167599031349257757188465131993628180719649788347520771741842922873756012513730086482985763599353635684235758899902124707796402748300690467061760 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) / ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2))))) + ((q11EdgeS003G014082F03LogUp - q11EdgeS003G014082F03LogDown) / q11EdgeS003G014082F03LogDown)) + ((q11EdgeS003G014082F03LogK : Rat) * L2.hi)) = N3.frac (10559919577608892288681323381644712331245285770068271743000315511783692272187395681041000335982872150004635179245888031114430510781840993915900595951236306493275367616666843) (2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3894575985066 : Int) * 2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000 ≤ (10559919577606380180619984723541016475487104975078424118533325611029842339588258966154550188219868972440230069686804176273538960492263031082166999450290260560276448291726117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2115347271980960825546885572198035264148523768757205090808976773287116581506002569409616887234244301878854729731689301708263493262428002908902249256648225791677415441825792 rfl
  have hInt114 : (10559919577606380180619984723541016475487104975078424118533325611029842339588258966154550188219868972440230069686804176273538960492263031082166999450290260560276448291726117 : Int) * 1099511627776 < ((3894575985066 : Int)+1) * 2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 865915491533656476375556849863068336642110264983424480147984811200259475983828854464523160412974077823972711553171008574613473254538011884546166512746974208322584558174207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) / ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2))))) + ((q11EdgeS003G014082F03LogK : Rat) * L2.lo))) = N3.frac (3894575985066) 1099511627776 := root129_rdn_cert (3894575985066 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3894575985068 : Int)-1) * 2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000 < (10559919577608892288681323381644712331245285770068271743000315511783692272187395681041000335982872150004635179245888031114430510781840993915900595951236306493275367616666843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1896176532138023148814606916439600191146996706923405676670244079704436401182184118710825673686451010575934171836394937403416610121918320409418721229759446006158134417031167 rfl
  have hInt118 : (10559919577608892288681323381644712331245285770068271743000315511783692272187395681041000335982872150004635179245888031114430510781840993915900595951236306493275367616666843 : Int) * 1099511627776 ≤ (3894575985068 : Int) * 2981262763514617301922442422061103600790634033740629570956961584487376057489831423874140047647218379702827441284860310282876966516966014793448415769395200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1085086231376594153107835505621503409643637326817223894286717504782939656307647305163314373960767369126893269448465372879460356395047694384029694539635753993841865582968832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) / ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2))))) + ((q11EdgeS003G014082F03LogUp - q11EdgeS003G014082F03LogDown) / q11EdgeS003G014082F03LogDown)) + ((q11EdgeS003G014082F03LogK : Rat) * L2.hi))) = N3.frac (3894575985068) 1099511627776 := root129_rup_cert (3894575985068 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G014082F03LogPositive.lo = N3.frac (1947287992533) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G014082F03LogPositive.hi = N3.frac (973643996267) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3894575985066 : Int) * 549755813888 = (1947287992533 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) / ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2))))) + ((q11EdgeS003G014082F03LogK : Rat) * L2.lo))) = q11EdgeS003G014082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3894575985068 : Int) * 274877906944 = (973643996267 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082F03LogY * q11EdgeS003G014082F03LogP6) / ((1 : Rat) - (q11EdgeS003G014082F03LogY ^ 2))))) + ((q11EdgeS003G014082F03LogUp - q11EdgeS003G014082F03LogDown) / q11EdgeS003G014082F03LogDown)) + ((q11EdgeS003G014082F03LogK : Rat) * L2.hi))) = q11EdgeS003G014082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G014082F03LogValue : QI := ⟨((1947287992533 : Rat) / 549755813888), ((973643996267 : Rat) / 274877906944)⟩
theorem q11EdgeS003G014082F03LogValue_exact : logI q11EdgeS003G014082F03LogArgument = q11EdgeS003G014082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082F03LogArgument q11EdgeS003G014082F03LogK q11EdgeS003G014082F03LogPositive q11EdgeS003G014082F03LogValue q11EdgeS003G014082F03LogK_exact q11EdgeS003G014082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F03LogArgument = N3.frac (1420755181415668184818891729736894025242521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (1420755181415668184818891729736894025242521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1420755181415668184818891729736894025242520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082F03LogPositive.lo = N3.frac (1947287992533) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G014082F03LogPositive.hi = N3.frac (973643996267) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G014082F03LogValue.lo = N3.frac (1947287992533) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G014082F03LogValue.hi = N3.frac (973643996267) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1947287992533 : Int) * 549755813888 = (1947287992533 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G014082F03LogPositive.lo = q11EdgeS003G014082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (973643996267 : Int) * 274877906944 = (973643996267 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G014082F03LogPositive.hi = q11EdgeS003G014082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082F03AtanMagnitude : Rat := ((1190714583746951790789 : Rat) / 54350358490000000000)
def q11EdgeS003G014082F03AtanReduced : Rat := ((54350358490000000000 : Rat) / 1190714583746951790789)
def q11EdgeS003G014082F03AtanRatio : Rat := ((54350358490000000000 : Rat) / 1190714583746951790789)
def q11EdgeS003G014082F03AtanDown : Rat := ((25093692455 : Rat) / 549755813888)
def q11EdgeS003G014082F03AtanUp : Rat := ((50187384911 : Rat) / 1099511627776)
def q11EdgeS003G014082F03AtanIndex : Nat := 0
theorem q11EdgeS003G014082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082F03AtanArgument = q11EdgeS003G014082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082F03AtanArgument = N3.frac (1190714583746951790789) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (1190714583746951790789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1190714583746951790789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082F03AtanMagnitude = N3.frac (1190714583746951790789) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1190714583746951790789 : Int) * 54350358490000000000 = (1190714583746951790789 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082F03AtanArgument = q11EdgeS003G014082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082F03AtanMagnitude = q11EdgeS003G014082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G014082F03AtanMagnitude = N3.frac (1190714583746951790789) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (1190714583746951790789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1136364225256951790788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1190714583746951790789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1190714583746951790789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (1190714583746951790789 : Int) = (54350358490000000000 : Int) * 1 * (1190714583746951790789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082F03AtanMagnitude) = N3.frac (54350358490000000000) (1190714583746951790789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082F03AtanReduced = N3.frac (54350358490000000000) (1190714583746951790789) := rfl
  have hInt14 : (1190714583746951790789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1190714583746951790789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 1190714583746951790789 = (54350358490000000000 : Int) * 1190714583746951790789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082F03AtanMagnitude) = q11EdgeS003G014082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082F03AtanIndex_exact : atIdx q11EdgeS003G014082F03AtanReduced = q11EdgeS003G014082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G014082F03AtanReduced = N3.frac (54350358490000000000) (1190714583746951790789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1190714583746951790789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190714583746951790788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (54350358490000000000 : Int) * 8 < (1 : Int) * 1190714583746951790789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 755911715826951790788 rfl
  have hBridge13 : q11EdgeS003G014082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G014082F03AtanIndex]
theorem q11EdgeS003G014082F03AtanRatio_exact : (q11EdgeS003G014082F03AtanReduced - (q11EdgeS003G014082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082F03AtanReduced * ((q11EdgeS003G014082F03AtanIndex : Rat) / 4)) = q11EdgeS003G014082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G014082F03AtanReduced = N3.frac (54350358490000000000) (1190714583746951790789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G014082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G014082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G014082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1190714583746951790789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1190714583746951790789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 1 - (0 : Int) * 1190714583746951790789) * (1190714583746951790789 : Int) = (54350358490000000000 : Int) * 1190714583746951790789 * 1 := rfl
  have hBridge16 : (q11EdgeS003G014082F03AtanReduced - ((q11EdgeS003G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (54350358490000000000) (1190714583746951790789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1190714583746951790789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1190714583746951790789 * 1 := rfl
  have hBridge22 : (q11EdgeS003G014082F03AtanReduced * ((q11EdgeS003G014082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082F03AtanReduced * ((q11EdgeS003G014082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1190714583746951790789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1190714583746951790789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54350358490000000000 : Int) * 1 * (1190714583746951790789 : Int) = (54350358490000000000 : Int) * 1190714583746951790789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082F03AtanReduced - ((q11EdgeS003G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082F03AtanReduced * ((q11EdgeS003G014082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54350358490000000000) (1190714583746951790789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082F03AtanRatio = N3.frac (54350358490000000000) (1190714583746951790789) := rfl
  have hInt35 : (1190714583746951790789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1190714583746951790789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54350358490000000000 : Int) * 1190714583746951790789 = (54350358490000000000 : Int) * 1190714583746951790789 := rfl
  have hBridge38 : ((q11EdgeS003G014082F03AtanReduced - ((q11EdgeS003G014082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082F03AtanReduced * ((q11EdgeS003G014082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082F03AtanDown_exact : rdn q11EdgeS003G014082F03AtanRatio = q11EdgeS003G014082F03AtanDown := by
  have hBridge1 : q11EdgeS003G014082F03AtanRatio = N3.frac (54350358490000000000) (1190714583746951790789) := rfl
  have hInt2 : 0 < (1190714583746951790789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50187384910 : Int) * 1190714583746951790789 ≤ (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1090341854698664406010 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 < ((50187384910 : Int)+1) * 1190714583746951790789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100372729048287384778 rfl
  have hBridge5 : (rdn q11EdgeS003G014082F03AtanRatio) = N3.frac (50187384910) 1099511627776 := root129_rdn_cert (50187384910 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50187384910 : Int) * 549755813888 = (25093692455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082F03AtanRatio) = q11EdgeS003G014082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082F03AtanUp_exact : rup q11EdgeS003G014082F03AtanRatio = q11EdgeS003G014082F03AtanUp := by
  have hBridge1 : q11EdgeS003G014082F03AtanRatio = N3.frac (54350358490000000000) (1190714583746951790789) := rfl
  have hInt2 : 0 < (1190714583746951790789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50187384911 : Int)-1) * 1190714583746951790789 < (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1090341854698664406009 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 ≤ (50187384911 : Int) * 1190714583746951790789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100372729048287384779 rfl
  have hBridge5 : (rup q11EdgeS003G014082F03AtanRatio) = N3.frac (50187384911) 1099511627776 := root129_rup_cert (50187384911 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082F03AtanUp = N3.frac (50187384911) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50187384911 : Int) * 1099511627776 = (50187384911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082F03AtanRatio) = q11EdgeS003G014082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082F03AtanH0 : Rat := ((1746345626129567278037854627809004000796366951738626355417709282367430413273746657887804953857855559646968091868220441457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G014082F03AtanH1 : Rat := ((1924988718232376267742256088776636436368787058749057702167188387729203663525706898226292286616191 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G014082F03AtanH2 : Rat := ((19103215215230032391840732445890661654554170998567348256975374608100903637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G014082F03AtanH3 : Rat := ((9028412248592434912539786866256723370930594175839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G014082F03AtanH4 : Rat := ((3318878763330995115098759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G014082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082F03AtanP1 : Rat := ((629693401026123927025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G014082F03AtanP2 : Rat := ((396513779295846929912378583613207525350625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G014082F03AtanP3 : Rat := ((249682110238523735506665963397564782919313067944065565038140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G014082F03AtanP4 : Rat := ((157223177171475609457736148072860626303138257789136824465953100475387402029187890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G014082F03AtanP5 : Rat := ((99002397153239323515055915573680502529773191904995287227275064784930203370205137414887106999701181640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G014082F03AtanP6 : Rat := ((62341156173162319189666126012627428952603375428035274058242113123412281689849798999014258506799350982877476381610957275390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G014082F03AtanH6_exact : hsum (-q11EdgeS003G014082F03AtanDown ^ 2) 6 0 = q11EdgeS003G014082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge8 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (-629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082F03AtanH5_exact : hsum (-q11EdgeS003G014082F03AtanDown ^ 2) 5 1 = q11EdgeS003G014082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge8 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (-629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-629693401026123927025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH6)) = q11EdgeS003G014082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F03AtanDown ^ 2) 5 0 q11EdgeS003G014082F03AtanH6 q11EdgeS003G014082F03AtanH5 q11EdgeS003G014082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_79f19df28c6f0a34 : q11EdgeS003G014082F03AtanH4 = N3.frac (3318878763330995115098759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanH4_exact : hsum (-q11EdgeS003G014082F03AtanDown ^ 2) 4 2 = q11EdgeS003G014082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge8 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (-629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F03AtanH4 = N3.frac (3318878763330995115098759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_79f19df28c6f0a34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-629693401026123927025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-629693401026123927025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH5) = N3.frac (-629693401026123927025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-629693401026123927025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318878763330995115098759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH5)) = N3.frac (3318878763330995115098759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318878763330995115098759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318878763330995115098759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH5)) = q11EdgeS003G014082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F03AtanDown ^ 2) 4 1 q11EdgeS003G014082F03AtanH5 q11EdgeS003G014082F03AtanH4 q11EdgeS003G014082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a57fa334a6a649c7 : q11EdgeS003G014082F03AtanH3 = N3.frac (9028412248592434912539786866256723370930594175839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanH3_exact : hsum (-q11EdgeS003G014082F03AtanDown ^ 2) 3 3 = q11EdgeS003G014082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge8 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (-629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F03AtanH3 = N3.frac (9028412248592434912539786866256723370930594175839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a57fa334a6a649c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F03AtanH4 = N3.frac (3318878763330995115098759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_79f19df28c6f0a34
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-629693401026123927025 : Int) * (3318878763330995115098759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2089876056075270549359005167896830455784061975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH4) = N3.frac (-2089876056075270549359005167896830455784061975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2089876056075270549359005167896830455784061975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9028412248592434912539786866256723370930594175839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH4)) = N3.frac (9028412248592434912539786866256723370930594175839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9028412248592434912539786866256723370930594175839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9028412248592434912539786866256723370930594175839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH4)) = q11EdgeS003G014082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F03AtanDown ^ 2) 3 2 q11EdgeS003G014082F03AtanH4 q11EdgeS003G014082F03AtanH3 q11EdgeS003G014082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2fc69130021cfab2 : q11EdgeS003G014082F03AtanH2 = N3.frac (19103215215230032391840732445890661654554170998567348256975374608100903637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanH2_exact : hsum (-q11EdgeS003G014082F03AtanDown ^ 2) 2 4 = q11EdgeS003G014082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge8 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (-629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F03AtanH2 = N3.frac (19103215215230032391840732445890661654554170998567348256975374608100903637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2fc69130021cfab2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F03AtanH3 = N3.frac (9028412248592434912539786866256723370930594175839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a57fa334a6a649c7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-629693401026123927025 : Int) * (9028412248592434912539786866256723370930594175839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5685131614682085385682160868250579928060614457792654787028508054148975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH3) = N3.frac (-5685131614682085385682160868250579928060614457792654787028508054148975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5685131614682085385682160868250579928060614457792654787028508054148975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19103215215230032391840732445890661654554170998567348256975374608100903637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH3)) = N3.frac (19103215215230032391840732445890661654554170998567348256975374608100903637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19103215215230032391840732445890661654554170998567348256975374608100903637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19103215215230032391840732445890661654554170998567348256975374608100903637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH3)) = q11EdgeS003G014082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F03AtanDown ^ 2) 2 3 q11EdgeS003G014082F03AtanH3 q11EdgeS003G014082F03AtanH2 q11EdgeS003G014082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d51d11ac30082138 : q11EdgeS003G014082F03AtanH1 = N3.frac (1924988718232376267742256088776636436368787058749057702167188387729203663525706898226292286616191) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanH1_exact : hsum (-q11EdgeS003G014082F03AtanDown ^ 2) 1 5 = q11EdgeS003G014082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge8 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (-629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F03AtanH1 = N3.frac (1924988718232376267742256088776636436368787058749057702167188387729203663525706898226292286616191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d51d11ac30082138
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F03AtanH2 = N3.frac (19103215215230032391840732445890661654554170998567348256975374608100903637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2fc69130021cfab2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-629693401026123927025 : Int) * (19103215215230032391840732445890661654554170998567348256975374608100903637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2405833711882439418876778899795354542247100096203195714712438079127417159167973083489909017985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH2) = N3.frac (-2405833711882439418876778899795354542247100096203195714712438079127417159167973083489909017985) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2405833711882439418876778899795354542247100096203195714712438079127417159167973083489909017985 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1924988718232376267742256088776636436368787058749057702167188387729203663525706898226292286616191 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH2)) = N3.frac (1924988718232376267742256088776636436368787058749057702167188387729203663525706898226292286616191) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1924988718232376267742256088776636436368787058749057702167188387729203663525706898226292286616191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1924988718232376267742256088776636436368787058749057702167188387729203663525706898226292286616191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH2)) = q11EdgeS003G014082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F03AtanDown ^ 2) 1 4 q11EdgeS003G014082F03AtanH2 q11EdgeS003G014082F03AtanH1 q11EdgeS003G014082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9acf344bdc8be4fd : q11EdgeS003G014082F03AtanH0 = N3.frac (1746345626129567278037854627809004000796366951738626355417709282367430413273746657887804953857855559646968091868220441457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanH0_exact : hsum (-q11EdgeS003G014082F03AtanDown ^ 2) 0 6 = q11EdgeS003G014082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge8 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (-629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F03AtanH0 = N3.frac (1746345626129567278037854627809004000796366951738626355417709282367430413273746657887804953857855559646968091868220441457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9acf344bdc8be4fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F03AtanH1 = N3.frac (1924988718232376267742256088776636436368787058749057702167188387729203663525706898226292286616191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d51d11ac30082138
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-629693401026123927025 : Int) * (1924988718232376267742256088776636436368787058749057702167188387729203663525706898226292286616191 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1212152692920663985145358712565558686529644385057135199133426697675838735697627149640583078800218854087472757867461775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH1) = N3.frac (-1212152692920663985145358712565558686529644385057135199133426697675838735697627149640583078800218854087472757867461775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1212152692920663985145358712565558686529644385057135199133426697675838735697627149640583078800218854087472757867461775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746345626129567278037854627809004000796366951738626355417709282367430413273746657887804953857855559646968091868220441457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH1)) = N3.frac (1746345626129567278037854627809004000796366951738626355417709282367430413273746657887804953857855559646968091868220441457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746345626129567278037854627809004000796366951738626355417709282367430413273746657887804953857855559646968091868220441457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746345626129567278037854627809004000796366951738626355417709282367430413273746657887804953857855559646968091868220441457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082F03AtanDown ^ 2)) * q11EdgeS003G014082F03AtanH1)) = q11EdgeS003G014082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F03AtanDown ^ 2) 0 5 q11EdgeS003G014082F03AtanH1 q11EdgeS003G014082F03AtanH0 q11EdgeS003G014082F03AtanH1_exact hBridge33
theorem q11EdgeS003G014082F03AtanP0_exact : (q11EdgeS003G014082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G014082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4fa44c8b2e81c3ec : q11EdgeS003G014082F03AtanP1 = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanP1_exact : (q11EdgeS003G014082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G014082F03AtanP1 = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fa44c8b2e81c3ec
  have hBridge2 : q11EdgeS003G014082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge10 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (629693401026123927025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F03AtanP0 * (q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (629693401026123927025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (629693401026123927025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F03AtanP0 * (q11EdgeS003G014082F03AtanDown ^ 2)) = q11EdgeS003G014082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03AtanDown ^ 2) 0 q11EdgeS003G014082F03AtanP0 q11EdgeS003G014082F03AtanP1 q11EdgeS003G014082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_81f3a29365f43618 : q11EdgeS003G014082F03AtanP2 = N3.frac (396513779295846929912378583613207525350625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanP2_exact : (q11EdgeS003G014082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G014082F03AtanP2 = N3.frac (396513779295846929912378583613207525350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_81f3a29365f43618
  have hBridge2 : q11EdgeS003G014082F03AtanP1 = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fa44c8b2e81c3ec
  have hBridge3 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge10 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (629693401026123927025 : Int) * (629693401026123927025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (396513779295846929912378583613207525350625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F03AtanP1 * (q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (396513779295846929912378583613207525350625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (396513779295846929912378583613207525350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (396513779295846929912378583613207525350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F03AtanP1 * (q11EdgeS003G014082F03AtanDown ^ 2)) = q11EdgeS003G014082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03AtanDown ^ 2) 1 q11EdgeS003G014082F03AtanP1 q11EdgeS003G014082F03AtanP2 q11EdgeS003G014082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fbd643f9e3efa58c : q11EdgeS003G014082F03AtanP3 = N3.frac (249682110238523735506665963397564782919313067944065565038140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanP3_exact : (q11EdgeS003G014082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G014082F03AtanP3 = N3.frac (249682110238523735506665963397564782919313067944065565038140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fbd643f9e3efa58c
  have hBridge2 : q11EdgeS003G014082F03AtanP2 = N3.frac (396513779295846929912378583613207525350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_81f3a29365f43618
  have hBridge3 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge10 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (396513779295846929912378583613207525350625 : Int) * (629693401026123927025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (249682110238523735506665963397564782919313067944065565038140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F03AtanP2 * (q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (249682110238523735506665963397564782919313067944065565038140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249682110238523735506665963397564782919313067944065565038140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (249682110238523735506665963397564782919313067944065565038140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F03AtanP2 * (q11EdgeS003G014082F03AtanDown ^ 2)) = q11EdgeS003G014082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03AtanDown ^ 2) 2 q11EdgeS003G014082F03AtanP2 q11EdgeS003G014082F03AtanP3 q11EdgeS003G014082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80e4da0551c4e21a : q11EdgeS003G014082F03AtanP4 = N3.frac (157223177171475609457736148072860626303138257789136824465953100475387402029187890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanP4_exact : (q11EdgeS003G014082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G014082F03AtanP4 = N3.frac (157223177171475609457736148072860626303138257789136824465953100475387402029187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80e4da0551c4e21a
  have hBridge2 : q11EdgeS003G014082F03AtanP3 = N3.frac (249682110238523735506665963397564782919313067944065565038140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fbd643f9e3efa58c
  have hBridge3 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge10 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249682110238523735506665963397564782919313067944065565038140625 : Int) * (629693401026123927025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (157223177171475609457736148072860626303138257789136824465953100475387402029187890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F03AtanP3 * (q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (157223177171475609457736148072860626303138257789136824465953100475387402029187890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157223177171475609457736148072860626303138257789136824465953100475387402029187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (157223177171475609457736148072860626303138257789136824465953100475387402029187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F03AtanP3 * (q11EdgeS003G014082F03AtanDown ^ 2)) = q11EdgeS003G014082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03AtanDown ^ 2) 3 q11EdgeS003G014082F03AtanP3 q11EdgeS003G014082F03AtanP4 q11EdgeS003G014082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a0033ba146566a63 : q11EdgeS003G014082F03AtanP5 = N3.frac (99002397153239323515055915573680502529773191904995287227275064784930203370205137414887106999701181640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanP5_exact : (q11EdgeS003G014082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G014082F03AtanP5 = N3.frac (99002397153239323515055915573680502529773191904995287227275064784930203370205137414887106999701181640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a0033ba146566a63
  have hBridge2 : q11EdgeS003G014082F03AtanP4 = N3.frac (157223177171475609457736148072860626303138257789136824465953100475387402029187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80e4da0551c4e21a
  have hBridge3 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge10 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157223177171475609457736148072860626303138257789136824465953100475387402029187890625 : Int) * (629693401026123927025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (99002397153239323515055915573680502529773191904995287227275064784930203370205137414887106999701181640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F03AtanP4 * (q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (99002397153239323515055915573680502529773191904995287227275064784930203370205137414887106999701181640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99002397153239323515055915573680502529773191904995287227275064784930203370205137414887106999701181640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (99002397153239323515055915573680502529773191904995287227275064784930203370205137414887106999701181640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F03AtanP4 * (q11EdgeS003G014082F03AtanDown ^ 2)) = q11EdgeS003G014082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03AtanDown ^ 2) 4 q11EdgeS003G014082F03AtanP4 q11EdgeS003G014082F03AtanP5 q11EdgeS003G014082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_145ae5041ebea56f : q11EdgeS003G014082F03AtanP6 = N3.frac (62341156173162319189666126012627428952603375428035274058242113123412281689849798999014258506799350982877476381610957275390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanP6_exact : (q11EdgeS003G014082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G014082F03AtanP6 = N3.frac (62341156173162319189666126012627428952603375428035274058242113123412281689849798999014258506799350982877476381610957275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_145ae5041ebea56f
  have hBridge2 : q11EdgeS003G014082F03AtanP5 = N3.frac (99002397153239323515055915573680502529773191904995287227275064784930203370205137414887106999701181640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a0033ba146566a63
  have hBridge3 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25093692455 : Int) * (25093692455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (629693401026123927025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F03AtanDown ^ 2) = (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanDown) := pow_two q11EdgeS003G014082F03AtanDown
  have hBridge10 : (q11EdgeS003G014082F03AtanDown ^ 2) = N3.frac (629693401026123927025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99002397153239323515055915573680502529773191904995287227275064784930203370205137414887106999701181640625 : Int) * (629693401026123927025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (62341156173162319189666126012627428952603375428035274058242113123412281689849798999014258506799350982877476381610957275390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F03AtanP5 * (q11EdgeS003G014082F03AtanDown ^ 2)) = N3.frac (62341156173162319189666126012627428952603375428035274058242113123412281689849798999014258506799350982877476381610957275390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62341156173162319189666126012627428952603375428035274058242113123412281689849798999014258506799350982877476381610957275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (62341156173162319189666126012627428952603375428035274058242113123412281689849798999014258506799350982877476381610957275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F03AtanP5 * (q11EdgeS003G014082F03AtanDown ^ 2)) = q11EdgeS003G014082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F03AtanDown ^ 2) 5 q11EdgeS003G014082F03AtanP5 q11EdgeS003G014082F03AtanP6 q11EdgeS003G014082F03AtanP5_exact hBridge19
def q11EdgeS003G014082F03AtanSeries : QI := ⟨((13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265 : Rat) / (693 * 2 ^ 507)), ((13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS003G014082F03AtanShifted : QI := ⟨((13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265 : Rat) / (693 * 2 ^ 507)), ((13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS003G014082F03AtanPositive : QI := ⟨((42234079156122870157302631102281670683122274592912292869325286912044101402272235106806275766418133675383593898489281260324945312719473139534813793811620148539412127652017 : Rat) / (66089630126953125 * 2 ^ 507)), ((42234079156148055135143871439435241686296390829365383054397533360955761194829373586419317971074534579085603352207023527146615109789954002356493999289100554683269346256719 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS003G014082F03AtanValue : QI := ⟨((52404882893 : Rat) / 34359738368), ((838478126289 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0986e0bbe6ff6ac1 : q11EdgeS003G014082F03AtanSeries.lo = N3.frac (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d664b34b6609f299 : q11EdgeS003G014082F03AtanSeries.hi = N3.frac (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanSeries_exact : atser q11EdgeS003G014082F03AtanRatio = q11EdgeS003G014082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082F03AtanRatio q11EdgeS003G014082F03AtanDown q11EdgeS003G014082F03AtanUp q11EdgeS003G014082F03AtanH0 q11EdgeS003G014082F03AtanP6 q11EdgeS003G014082F03AtanSeries
    q11EdgeS003G014082F03AtanDown_exact q11EdgeS003G014082F03AtanUp_exact q11EdgeS003G014082F03AtanH0_exact q11EdgeS003G014082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F03AtanDown = N3.frac (25093692455) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G014082F03AtanUp = N3.frac (50187384911) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082F03AtanH0 = N3.frac (1746345626129567278037854627809004000796366951738626355417709282367430413273746657887804953857855559646968091868220441457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9acf344bdc8be4fd
  have hBridge7 : q11EdgeS003G014082F03AtanP6 = N3.frac (62341156173162319189666126012627428952603375428035274058242113123412281689849798999014258506799350982877476381610957275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_145ae5041ebea56f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25093692455 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25093692455 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G014082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (25093692455 : Int) * (1746345626129567278037854627809004000796366951738626355417709282367430413273746657887804953857855559646968091868220441457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (43822260062229773257313399878237636875848607368254917307009519792327053099304948358620677407134493199592925670539310146066290106935 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanH0) = N3.frac (43822260062229773257313399878237636875848607368254917307009519792327053099304948358620677407134493199592925670539310146066290106935) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25093692455 : Int) * (62341156173162319189666126012627428952603375428035274058242113123412281689849798999014258506799350982877476381610957275390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1564369800298459962540026580292148148633991874586021152109167344648227256894918551224830651129490439957929363266671579326797083740234375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanP6) = N3.frac (1564369800298459962540026580292148148633991874586021152109167344648227256894918551224830651129490439957929363266671579326797083740234375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1564369800298459962540026580292148148633991874586021152109167344648227256894918551224830651129490439957929363266671579326797083740234375 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (120336138484496920195386660022472934510307067275847780931474411126786712068839888555756203933037726150609951020513198409753621826171875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanP6) / (13 : Rat)) = N3.frac (120336138484496920195386660022472934510307067275847780931474411126786712068839888555756203933037726150609951020513198409753621826171875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((43822260062229773257313399878237636875848607368254917307009519792327053099304948358620677407134493199592925670539310146066290106935 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (120336138484496920195386660022472934510307067275847780931474411126786712068839888555756203933037726150609951020513198409753621826171875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanH0) - ((q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanP6) / (13 : Rat))) = N3.frac (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((43822260062229773257313399878237636875848607368254917307009519792327053099304948358620677407134493199592925670539310146066290106935 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (120336138484496920195386660022472934510307067275847780931474411126786712068839888555756203933037726150609951020513198409753621826171875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (13244465415774139867665344505888348751105286841525274130741262111779022842567543375449315858201372164297214046519615372590422458151472391495094726598342015 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanH0) + ((q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanP6) / (13 : Rat))) = N3.frac (13244465415774139867665344505888348751105286841525274130741262111779022842567543375449315858201372164297214046519615372590422458151472391495094726598342015) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50187384911 : Int) * 549755813888 - (25093692455 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G014082F03AtanUp - q11EdgeS003G014082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((13244465415774139867665344505888348751105286841525274130741262111779022842567543375449315858201372164297214046519615372590422458151472391495094726598342015 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanH0) + ((q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G014082F03AtanUp - q11EdgeS003G014082F03AtanDown)) = N3.frac (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G014082F03AtanSeries.lo = N3.frac (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0986e0bbe6ff6ac1
  have hBridge52 : q11EdgeS003G014082F03AtanSeries.hi = N3.frac (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d664b34b6609f299
  have hInt53 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanH0) - ((q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanP6) / (13 : Rat))) = q11EdgeS003G014082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanH0) + ((q11EdgeS003G014082F03AtanDown * q11EdgeS003G014082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G014082F03AtanUp - q11EdgeS003G014082F03AtanDown)) = q11EdgeS003G014082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_53fbcbada8dfd646 : q11EdgeS003G014082F03AtanShifted.lo = N3.frac (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71244f91d6aa59ea : q11EdgeS003G014082F03AtanShifted.hi = N3.frac (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanShifted_exact : atanS q11EdgeS003G014082F03AtanReduced = q11EdgeS003G014082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082F03AtanReduced q11EdgeS003G014082F03AtanRatio q11EdgeS003G014082F03AtanIndex q11EdgeS003G014082F03AtanSeries q11EdgeS003G014082F03AtanShifted
    q11EdgeS003G014082F03AtanIndex_exact q11EdgeS003G014082F03AtanRatio_exact q11EdgeS003G014082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F03AtanSeries.lo = N3.frac (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0986e0bbe6ff6ac1
  have hBridge5 : q11EdgeS003G014082F03AtanSeries.hi = N3.frac (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d664b34b6609f299
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G014082F03AtanSeries.lo) = N3.frac (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G014082F03AtanSeries.hi) = N3.frac (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G014082F03AtanShifted.lo = N3.frac (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53fbcbada8dfd646
  have hBridge17 : q11EdgeS003G014082F03AtanShifted.hi = N3.frac (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71244f91d6aa59ea
  have hInt18 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G014082F03AtanSeries.lo) = q11EdgeS003G014082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G014082F03AtanSeries.hi) = q11EdgeS003G014082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G014082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_25f52a5514e64a25 : q11EdgeS003G014082F03AtanPositive.lo = N3.frac (42234079156122870157302631102281670683122274592912292869325286912044101402272235106806275766418133675383593898489281260324945312719473139534813793811620148539412127652017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b5ce1ea1a94a59a : q11EdgeS003G014082F03AtanPositive.hi = N3.frac (42234079156148055135143871439435241686296390829365383054397533360955761194829373586419317971074534579085603352207023527146615109789954002356493999289100554683269346256719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F03AtanPositive_exact : atanP q11EdgeS003G014082F03AtanMagnitude = q11EdgeS003G014082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082F03AtanMagnitude q11EdgeS003G014082F03AtanReduced q11EdgeS003G014082F03AtanShifted q11EdgeS003G014082F03AtanPositive
    q11EdgeS003G014082F03AtanReduced_exact q11EdgeS003G014082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F03AtanMagnitude = N3.frac (1190714583746951790789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (1190714583746951790789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1136364225256951790788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082F03AtanShifted.lo = N3.frac (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53fbcbada8dfd646
  have hBridge24 : q11EdgeS003G014082F03AtanShifted.hi = N3.frac (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71244f91d6aa59ea
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (13244465416038223332676206641672949200354147223591165062487700711332904162516320550132189097305787707439670093396295067813461372905689365023628269288437119 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42234079156122870157302631102281670683122274592912292869325286912044101402272235106806275766418133675383593898489281260324945312719473139534813793811620148539412127652017 : Int) * 100000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082F03AtanShifted.hi) = N3.frac (42234079156122870157302631102281670683122274592912292869325286912044101402272235106806275766418133675383593898489281260324945312719473139534813793811620148539412127652017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (13244465415774139700879456566375617360299376050377786899455666867453998471544009553722932930789286626019115395329326927845030343720179395576574875524123265 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42234079156148055135143871439435241686296390829365383054397533360955761194829373586419317971074534579085603352207023527146615109789954002356493999289100554683269346256719 : Int) * 200000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082F03AtanShifted.lo) = N3.frac (42234079156148055135143871439435241686296390829365383054397533360955761194829373586419317971074534579085603352207023527146615109789954002356493999289100554683269346256719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082F03AtanPositive.lo = N3.frac (42234079156122870157302631102281670683122274592912292869325286912044101402272235106806275766418133675383593898489281260324945312719473139534813793811620148539412127652017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25f52a5514e64a25
  have hBridge46 : q11EdgeS003G014082F03AtanPositive.hi = N3.frac (42234079156148055135143871439435241686296390829365383054397533360955761194829373586419317971074534579085603352207023527146615109789954002356493999289100554683269346256719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b5ce1ea1a94a59a
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42234079156122870157302631102281670683122274592912292869325286912044101402272235106806275766418133675383593898489281260324945312719473139534813793811620148539412127652017 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42234079156122870157302631102281670683122274592912292869325286912044101402272235106806275766418133675383593898489281260324945312719473139534813793811620148539412127652017 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082F03AtanShifted.hi) = q11EdgeS003G014082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42234079156148055135143871439435241686296390829365383054397533360955761194829373586419317971074534579085603352207023527146615109789954002356493999289100554683269346256719 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42234079156148055135143871439435241686296390829365383054397533360955761194829373586419317971074534579085603352207023527146615109789954002356493999289100554683269346256719 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082F03AtanShifted.lo) = q11EdgeS003G014082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082F03AtanValue_exact : atanI q11EdgeS003G014082F03AtanArgument = q11EdgeS003G014082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082F03AtanArgument q11EdgeS003G014082F03AtanMagnitude q11EdgeS003G014082F03AtanPositive q11EdgeS003G014082F03AtanValue
    q11EdgeS003G014082F03AtanMagnitude_exact q11EdgeS003G014082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F03AtanArgument = N3.frac (1190714583746951790789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (1190714583746951790789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1190714583746951790789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082F03AtanPositive.lo = N3.frac (42234079156122870157302631102281670683122274592912292869325286912044101402272235106806275766418133675383593898489281260324945312719473139534813793811620148539412127652017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25f52a5514e64a25
  have hBridge10 : q11EdgeS003G014082F03AtanPositive.hi = N3.frac (42234079156148055135143871439435241686296390829365383054397533360955761194829373586419317971074534579085603352207023527146615109789954002356493999289100554683269346256719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b5ce1ea1a94a59a
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1676956252576 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42234079156122870157302631102281670683122274592912292869325286912044101402272235106806275766418133675383593898489281260324945312719473139534813793811620148539412127652017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21638898811917902046410397126037919301877276134814178993579081340452993663706079178613018893484309906804586149606749967959049823517710191233197381897537364784712559624192 rfl
  have hInt13 : (42234079156122870157302631102281670683122274592912292869325286912044101402272235106806275766418133675383593898489281260324945312719473139534813793811620148539412127652017 : Int) * 1099511627776 < ((1676956252576 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6052259528805075442836922941119383096635088829881181103001984554207903808320769778102144363130089274171542660212575339772731899947848614747718995292862635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS003G014082F03AtanPositive.lo) = N3.frac (1676956252576) 1099511627776 := root129_rdn_cert (1676956252576 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1676956252578 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42234079156148055135143871439435241686296390829365383054397533360955761194829373586419317971074534579085603352207023527146615109789954002356493999289100554683269346256719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21638916452919578163716981250046422796133009224233608100892697586221915399661055263044940043903749625163791984517701147567277780174714533114913675085179016168480067026943 rfl
  have hInt17 : (42234079156148055135143871439435241686296390829365383054397533360955761194829373586419317971074534579085603352207023527146615109789954002356493999289100554683269346256719 : Int) * 1099511627776 ≤ (1676956252578 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6052241887803399325530338817110879602379355740461751995688368308438982072365793693670223212710649555812336825301624160164503943290844272866002702105220983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS003G014082F03AtanPositive.hi) = N3.frac (1676956252578) 1099511627776 := root129_rup_cert (1676956252578 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082F03AtanValue.lo = N3.frac (52404882893) (34359738368) := rfl
  have hBridge20 : q11EdgeS003G014082F03AtanValue.hi = N3.frac (838478126289) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676956252576 : Int) * 34359738368 = (52404882893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082F03AtanPositive.lo) = q11EdgeS003G014082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676956252578 : Int) * 549755813888 = (838478126289 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082F03AtanPositive.hi) = q11EdgeS003G014082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082F03 : EV := ⟨⟨((5426595282201 : Rat) / 1099511627776), ((169581102569 : Rat) / 34359738368)⟩, ⟨((1947287992533 : Rat) / 1099511627776), ((973643996267 : Rat) / 549755813888)⟩, ⟨((52404882893 : Rat) / 34359738368), ((838478126289 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G014082F03AtU_exact : edge q11EdgeS003G014082F03U q11EdgeS003G014082Y = q11EdgeS003G014082F03 := by
  refine q11Edge082_exact q11EdgeS003G014082F03U q11EdgeS003G014082Y q11EdgeS003G014082F03LogArgument q11EdgeS003G014082F03AtanArgument q11EdgeS003G014082F03LogValue q11EdgeS003G014082F03AtanValue q11EdgeS003G014082F03
    q11EdgeS003G014082F03LogArgument_exact q11EdgeS003G014082F03AtanArgument_exact q11EdgeS003G014082F03LogValue_exact q11EdgeS003G014082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F03U = N3.frac (1190714583746951790789) (202816461802779805000) := rfl
  have hBridge5 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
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
  have hInt17 : 0 < (202816461802779805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202816461802779804999 rfl
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (1190714583746951790789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1190714583746951790789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082F03LogValue.lo = N3.frac (1947287992533) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G014082F03LogValue.hi = N3.frac (973643996267) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1947287992533 : Int) * (1099511627776 : Int) = (1947287992533 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.lo) = N3.frac (1947287992533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (973643996267 : Int) * (549755813888 : Int) = (973643996267 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.hi) = N3.frac (973643996267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082F03AtanValue.lo = N3.frac (52404882893) (34359738368) := rfl
  have hBridge37 : q11EdgeS003G014082F03AtanValue.hi = N3.frac (838478126289) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1947287992533 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (847776364757 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.lo) - (1 : Rat)) = N3.frac (847776364757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (222999058056543350877249863680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1190714583746951790789 : Int) * (847776364757 : Int) * (222999058056543350877249863680000 : Int) = (1009459681272135225174829616823273 : Int) * 202816461802779805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.lo) - (1 : Rat))) = N3.frac (1009459681272135225174829616823273) (222999058056543350877249863680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10888625881667155804553216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (52404882893 : Int) * (10888625881667155804553216 : Int) = (4450350268532841111828125 : Int) * 40563292360555961 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082F03AtanValue.lo) = N3.frac (4450350268532841111828125) (10888625881667155804553216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (222999058056543350877249863680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10888625881667155804553216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (222999058056543350877249863680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1009459681272135225174829616823273 : Int) * 10888625881667155804553216 + (4450350268532841111828125 : Int) * 222999058056543350877249863680000) * (222999058056543350877249863680000 : Int) = (1100602854771687811145069616823273 : Int) * 222999058056543350877249863680000 * 10888625881667155804553216 := rfl
  have hBridge57 : ((q11EdgeS003G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F03AtanValue.lo)) = N3.frac (1100602854771687811145069616823273) (222999058056543350877249863680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((973643996267 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (423888182379 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.hi) - (1 : Rat)) = N3.frac (423888182379) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (111499529028271675438624931840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1190714583746951790789 : Int) * (423888182379 : Int) * (111499529028271675438624931840000 : Int) = (504729840636662969879288284307031 : Int) * 202816461802779805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.hi) - (1 : Rat))) = N3.frac (504729840636662969879288284307031) (111499529028271675438624931840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (838478126289 : Int) * (174218014106674492872851456 : Int) = (71205604296610380224390625 : Int) * 40563292360555961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082F03AtanValue.hi) = N3.frac (71205604296610380224390625) (174218014106674492872851456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (111499529028271675438624931840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (111499529028271675438624931840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((504729840636662969879288284307031 : Int) * 174218014106674492872851456 + (71205604296610380224390625 : Int) * 111499529028271675438624931840000) * (111499529028271675438624931840000 : Int) = (550301427386493613222898284307031 : Int) * 111499529028271675438624931840000 * 174218014106674492872851456 := rfl
  have hBridge77 : ((q11EdgeS003G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F03AtanValue.hi)) = N3.frac (550301427386493613222898284307031) (111499529028271675438624931840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (222999058056543350877249863680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5426595282201 : Int) * 222999058056543350877249863680000 ≤ (1100602854771687811145069616823273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25946302694083962839109990350848 rfl
  have hInt80 : (1100602854771687811145069616823273 : Int) * 1099511627776 < ((5426595282201 : Int)+1) * 222999058056543350877249863680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197052755362459388038139873329151 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F03AtanValue.lo))) = N3.frac (5426595282201) 1099511627776 := root129_rdn_cert (5426595282201 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (111499529028271675438624931840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5426595282208 : Int)-1) * 111499529028271675438624931840000 < (550301427386493613222898284307031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58337093407077588590351200813055 rfl
  have hInt84 : (550301427386493613222898284307031 : Int) * 1099511627776 ≤ (5426595282208 : Int) * 111499529028271675438624931840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53162435621194086848273731026944 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F03AtanValue.hi))) = N3.frac (5426595282208) 1099511627776 := root129_rup_cert (5426595282208 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082F03.g.lo = N3.frac (5426595282201) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5426595282201 : Int) * 1099511627776 = (5426595282201 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F03AtanValue.lo))) = q11EdgeS003G014082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082F03.g.hi = N3.frac (169581102569) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5426595282208 : Int) * 34359738368 = (169581102569 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F03AtanValue.hi))) = q11EdgeS003G014082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082F03.l.lo = N3.frac (1947287992533) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1947287992533 : Int) * 1099511627776 = (1947287992533 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.lo) = q11EdgeS003G014082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082F03.l.hi = N3.frac (973643996267) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (973643996267 : Int) * 549755813888 = (973643996267 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F03LogValue.hi) = q11EdgeS003G014082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082F03.a.lo = N3.frac (52404882893) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52404882893 : Int) * 34359738368 = (52404882893 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS003G014082F03AtanValue.lo = q11EdgeS003G014082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082F03.a.hi = N3.frac (838478126289) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (838478126289 : Int) * 549755813888 = (838478126289 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G014082F03AtanValue.hi = q11EdgeS003G014082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082F03_exact : edge (q11EdgeS003G014082X + frequencyEdge 3) q11EdgeS003G014082Y = q11EdgeS003G014082F03 := by
  rw [q11EdgeS003G014082F03U_exact]
  exact q11EdgeS003G014082F03AtU_exact

end Li2Lean.P0.Q11Data
end
