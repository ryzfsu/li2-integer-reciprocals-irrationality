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
def q11EdgeS003G014082F00U : Rat := ((582265198338612375789 : Rat) / 202816461802779805000)
def q11EdgeS003G014082F00LogArgument : Rat := ((341986722664295123262823323481470953372521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082F00AtanArgument : Rat := ((582265198338612375789 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082F00U_exact : q11EdgeS003G014082X + frequencyEdge 0 = q11EdgeS003G014082F00U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 2 + (1 : Int) * 202816461802779805000) * (202816461802779805000 : Int) = (582265198338612375789 : Int) * 202816461802779805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G014082X + frequencyEdge 0) = N3.frac (582265198338612375789) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082F00U = N3.frac (582265198338612375789) (202816461802779805000) := rfl
  have hInt9 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (582265198338612375789 : Int) * 202816461802779805000 = (582265198338612375789 : Int) * 202816461802779805000 := rfl
  have hBridge12 : (q11EdgeS003G014082X + frequencyEdge 0) = q11EdgeS003G014082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082F00LogArgument_exact : q11EdgeS003G014082F00U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082F00LogArgument := by
  have hBridge1 : q11EdgeS003G014082F00U = N3.frac (582265198338612375789) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (582265198338612375789 : Int) * (582265198338612375789 : Int) * (41134517178198439669195625315838025000000 : Int) = (339032761196303608182723323481470953372521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082F00U * q11EdgeS003G014082F00U) = N3.frac (339032761196303608182723323481470953372521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00U ^ 2) = (q11EdgeS003G014082F00U * q11EdgeS003G014082F00U) := pow_two q11EdgeS003G014082F00U
  have hBridge8 : (q11EdgeS003G014082F00U ^ 2) = N3.frac (339032761196303608182723323481470953372521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((339032761196303608182723323481470953372521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (341986722664295123262823323481470953372521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082F00U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (341986722664295123262823323481470953372521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082F00LogArgument = N3.frac (341986722664295123262823323481470953372521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341986722664295123262823323481470953372521 : Int) * 41134517178198439669195625315838025000000 = (341986722664295123262823323481470953372521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082F00U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082F00AtanArgument_exact : q11EdgeS003G014082F00U / q11EdgeS003G014082Y = q11EdgeS003G014082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G014082F00U = N3.frac (582265198338612375789) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (582265198338612375789 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (582265198338612375789 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082F00U / q11EdgeS003G014082Y) = N3.frac (582265198338612375789) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082F00AtanArgument = N3.frac (582265198338612375789) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (582265198338612375789 : Int) * 54350358490000000000 = (582265198338612375789 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082F00U / q11EdgeS003G014082Y) = q11EdgeS003G014082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082F00LogK : Int := 3
def q11EdgeS003G014082F00LogDown : Rat := ((571324285401 : Rat) / 549755813888)
def q11EdgeS003G014082F00LogUp : Rat := ((1142648570803 : Rat) / 1099511627776)
def q11EdgeS003G014082F00LogY : Rat := ((21568471513 : Rat) / 1121080099289)
theorem q11EdgeS003G014082F00LogK_exact : logRed q11EdgeS003G014082F00LogArgument = q11EdgeS003G014082F00LogK := by
  have hBridge1 : q11EdgeS003G014082F00LogArgument = N3.frac (341986722664295123262823323481470953372521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1339809902194784630788771084074641729881 : Int) * 341986722664295123262823323481470953372521 + (-11138995395516922844704790795151585731778 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082F00LogArgument.num = (341986722664295123262823323481470953372521 : Int) ∧ q11EdgeS003G014082F00LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (1339809902194784630788771084074641729881) (-11138995395516922844704790795151585731778) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 341986722664295123262823323481470953372521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (341986722664295123262823323481470953372521 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 341986722664295123262823323481470953372521 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 41134517178198439669195625315838025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (41134517178198439669195625315838025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 41134517178198439669195625315838025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (329076137425587517353565002526704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341986722664295123262823323481470953372521 : Int) * 1 * (329076137425587517353565002526704200000000 : Int) = (341986722664295123262823323481470953372521 : Int) * 41134517178198439669195625315838025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082F00LogArgument / pow2z (3 : Int)) = N3.frac (341986722664295123262823323481470953372521) (329076137425587517353565002526704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (329076137425587517353565002526704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329076137425587517353565002526704199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (341986722664295123262823323481470953372521 : Int) * 3 ≤ (4 : Int) * 329076137425587517353565002526704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290344381709464699625790039662403939882437 rfl
  have hBridge42 : (q11EdgeS003G014082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (329076137425587517353565002526704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329076137425587517353565002526704199999999 rfl
  have hInt45 : (2 : Int) * 329076137425587517353565002526704200000000 ≤ (341986722664295123262823323481470953372521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367807893141710335081339965391004460117563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G014082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 341986722664295123262823323481470953372521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G014082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G014082F00LogDown_exact : rdn (q11EdgeS003G014082F00LogArgument / pow2z q11EdgeS003G014082F00LogK) = q11EdgeS003G014082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G014082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F00LogArgument = N3.frac (341986722664295123262823323481470953372521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329076137425587517353565002526704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (341986722664295123262823323481470953372521 : Int) * 1 * (329076137425587517353565002526704200000000 : Int) = (341986722664295123262823323481470953372521 : Int) * 41134517178198439669195625315838025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F00LogArgument / pow2z q11EdgeS003G014082F00LogK) = N3.frac (341986722664295123262823323481470953372521) (329076137425587517353565002526704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (329076137425587517353565002526704200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1142648570802 : Int) * 329076137425587517353565002526704200000000 ≤ (341986722664295123262823323481470953372521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8482245143013209866258348072393218743296 rfl
  have hInt18 : (341986722664295123262823323481470953372521 : Int) * 1099511627776 < ((1142648570802 : Int)+1) * 329076137425587517353565002526704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320593892282574307487306654454310981256703 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082F00LogArgument / pow2z q11EdgeS003G014082F00LogK)) = N3.frac (1142648570802) 1099511627776 := root129_rdn_cert (1142648570802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082F00LogDown = N3.frac (571324285401) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1142648570802 : Int) * 549755813888 = (571324285401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082F00LogArgument / pow2z q11EdgeS003G014082F00LogK)) = q11EdgeS003G014082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082F00LogUp_exact : rup (q11EdgeS003G014082F00LogArgument / pow2z q11EdgeS003G014082F00LogK) = q11EdgeS003G014082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G014082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G014082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F00LogArgument = N3.frac (341986722664295123262823323481470953372521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329076137425587517353565002526704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (341986722664295123262823323481470953372521 : Int) * 1 * (329076137425587517353565002526704200000000 : Int) = (341986722664295123262823323481470953372521 : Int) * 41134517178198439669195625315838025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F00LogArgument / pow2z q11EdgeS003G014082F00LogK) = N3.frac (341986722664295123262823323481470953372521) (329076137425587517353565002526704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (329076137425587517353565002526704200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1142648570803 : Int)-1) * 329076137425587517353565002526704200000000 < (341986722664295123262823323481470953372521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8482245143013209866258348072393218743295 rfl
  have hInt18 : (341986722664295123262823323481470953372521 : Int) * 1099511627776 ≤ (1142648570803 : Int) * 329076137425587517353565002526704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320593892282574307487306654454310981256704 rfl
  have hBridge19 : (rup (q11EdgeS003G014082F00LogArgument / pow2z q11EdgeS003G014082F00LogK)) = N3.frac (1142648570803) 1099511627776 := root129_rup_cert (1142648570803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082F00LogUp = N3.frac (1142648570803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1142648570803 : Int) * 1099511627776 = (1142648570803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082F00LogArgument / pow2z q11EdgeS003G014082F00LogK)) = q11EdgeS003G014082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082F00LogY_exact : logCoordinate q11EdgeS003G014082F00LogDown = q11EdgeS003G014082F00LogY := by
  have hBridge1 : q11EdgeS003G014082F00LogDown = N3.frac (571324285401) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((571324285401 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (21568471513 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082F00LogDown - (1 : Rat)) = N3.frac (21568471513) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((571324285401 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1121080099289 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082F00LogDown + (1 : Rat)) = N3.frac (1121080099289) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21568471513 : Int) * 549755813888 * (1121080099289 : Int) = (21568471513 : Int) * 549755813888 * (1121080099289 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082F00LogDown - (1 : Rat)) / (q11EdgeS003G014082F00LogDown + (1 : Rat))) = N3.frac (21568471513) (1121080099289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082F00LogDown = ((q11EdgeS003G014082F00LogDown - (1 : Rat)) / (q11EdgeS003G014082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082F00LogDown = N3.frac (21568471513) (1121080099289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt23 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21568471513 : Int) * 1121080099289 = (21568471513 : Int) * 1121080099289 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082F00LogDown = q11EdgeS003G014082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082F00LogH0 : Rat := ((10867340227330471936571603722509102200331234145661933774422303983881549620590154774423404475566216995522270985063096558057388 : Rat) / 10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465)
def q11EdgeS003G014082F00LogH1 : Rat := ((2882515128207135291695758573102286929595328657458433394499887142562804095227156721217882100614962467 : Rat) / 8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665)
def q11EdgeS003G014082F00LogH2 : Rat := ((1376156841301764520439732756876922695562908220527804921821604691908070737248 : Rat) / 6878964985083509320727067153024023163166752193379519638196976629432912411865)
def q11EdgeS003G014082F00LogH3 : Rat := ((156425234655675097862453453253198204554559738805775 : Rat) / 1094661409141508676642913896367439336417397143438613)
def q11EdgeS003G014082F00LogH4 : Rat := ((13829213269910838913943252 : Rat) / 124425238313161575732246579)
def q11EdgeS003G014082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082F00LogP1 : Rat := ((465198963407092509169 : Rat) / 1256820589021834098305521)
def q11EdgeS003G014082F00LogP2 : Rat := ((216410075555033395386697894515512349070561 : Rat) / 1579597992989190009585734338192553155003459081441)
def q11EdgeS003G014082F00LogP3 : Rat := ((100673742819052105631412259798460247125008196804983082520473809 : Rat) / 1985271279966380756342587922950656035545960228969558337141984597238935761)
def q11EdgeS003G014082F00LogP4 : Rat := ((46833320801735262754341960703374747865701232764997448468100574241315934720556854721 : Rat) / 2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481)
def q11EdgeS003G014082F00LogP5 : Rat := ((21786812289879066911747534750529262139710698984859478005005652729526522610725815972604951156294493436849 : Rat) / 3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601)
def q11EdgeS003G014082F00LogP6 : Rat := ((10135202493196645404633441616424424252791558062974764154151244500843175311197308050720244743146537000841074009091661854968481 : Rat) / 3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121)
theorem q11EdgeS003G014082F00LogH6_exact : hsum (q11EdgeS003G014082F00LogY ^ 2) 6 0 = q11EdgeS003G014082F00LogH6 := by
  have hBridge1 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt2 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge6 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge8 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082F00LogH5_exact : hsum (q11EdgeS003G014082F00LogY ^ 2) 5 1 = q11EdgeS003G014082F00LogH5 := by
  have hBridge1 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt2 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge6 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge8 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (465198963407092509169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1256820589021834098305521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH6)) = q11EdgeS003G014082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 5 0 q11EdgeS003G014082F00LogH6 q11EdgeS003G014082F00LogH5 q11EdgeS003G014082F00LogH6_exact hBridge32
theorem q11EdgeS003G014082F00LogH4_exact : hsum (q11EdgeS003G014082F00LogY ^ 2) 4 2 = q11EdgeS003G014082F00LogH4 := by
  have hBridge1 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt2 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge6 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge8 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F00LogH4 = N3.frac (13829213269910838913943252) (124425238313161575732246579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13825026479240175081360731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (465198963407092509169 : Int) * (1 : Int) * (13825026479240175081360731 : Int) = (465198963407092509169 : Int) * 1256820589021834098305521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH5) = N3.frac (465198963407092509169) (13825026479240175081360731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13825026479240175081360731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124425238313161575732246579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13825026479240175081360731 + (465198963407092509169 : Int) * 9) * (124425238313161575732246579 : Int) = (13829213269910838913943252 : Int) * 9 * 13825026479240175081360731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH5)) = N3.frac (13829213269910838913943252) (124425238313161575732246579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124425238313161575732246579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124425238313161575732246579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13829213269910838913943252 : Int) * 124425238313161575732246579 = (13829213269910838913943252 : Int) * 124425238313161575732246579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH5)) = q11EdgeS003G014082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 4 1 q11EdgeS003G014082F00LogH5 q11EdgeS003G014082F00LogH4 q11EdgeS003G014082F00LogH5_exact hBridge32
theorem q11EdgeS003G014082F00LogH3_exact : hsum (q11EdgeS003G014082F00LogY ^ 2) 3 3 = q11EdgeS003G014082F00LogH3 := by
  have hBridge1 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt2 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge6 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge8 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F00LogH3 = N3.frac (156425234655675097862453453253198204554559738805775) (1094661409141508676642913896367439336417397143438613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F00LogH4 = N3.frac (13829213269910838913943252) (124425238313161575732246579) := rfl
  have hInt19 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124425238313161575732246579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156380201305929810948987699481062762345342449062659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (465198963407092509169 : Int) * (13829213269910838913943252 : Int) * (156380201305929810948987699481062762345342449062659 : Int) = (6433335677898130495107681733634601316755677588 : Int) * 1256820589021834098305521 * 124425238313161575732246579 := rfl
  have hBridge23 : ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH4) = N3.frac (6433335677898130495107681733634601316755677588) (156380201305929810948987699481062762345342449062659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156380201305929810948987699481062762345342449062659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1094661409141508676642913896367439336417397143438613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 156380201305929810948987699481062762345342449062659 + (6433335677898130495107681733634601316755677588 : Int) * 7) * (1094661409141508676642913896367439336417397143438613 : Int) = (156425234655675097862453453253198204554559738805775 : Int) * 7 * 156380201305929810948987699481062762345342449062659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH4)) = N3.frac (156425234655675097862453453253198204554559738805775) (1094661409141508676642913896367439336417397143438613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1094661409141508676642913896367439336417397143438613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1094661409141508676642913896367439336417397143438613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156425234655675097862453453253198204554559738805775 : Int) * 1094661409141508676642913896367439336417397143438613 = (156425234655675097862453453253198204554559738805775 : Int) * 1094661409141508676642913896367439336417397143438613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH4)) = q11EdgeS003G014082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 3 2 q11EdgeS003G014082F00LogH4 q11EdgeS003G014082F00LogH3 q11EdgeS003G014082F00LogH4_exact hBridge32
theorem q11EdgeS003G014082F00LogH2_exact : hsum (q11EdgeS003G014082F00LogY ^ 2) 2 4 = q11EdgeS003G014082F00LogH2 := by
  have hBridge1 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt2 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge6 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge8 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F00LogH2 = N3.frac (1376156841301764520439732756876922695562908220527804921821604691908070737248) (6878964985083509320727067153024023163166752193379519638196976629432912411865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F00LogH3 = N3.frac (156425234655675097862453453253198204554559738805775) (1094661409141508676642913896367439336417397143438613) := rfl
  have hInt19 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1094661409141508676642913896367439336417397143438613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1375792997016701864145413430604804632633350438675903927639395325886582482373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (465198963407092509169 : Int) * (156425234655675097862453453253198204554559738805775 : Int) * (1375792997016701864145413430604804632633350438675903927639395325886582482373 : Int) = (72768857012531258863865254423612585911556370380198836441873204297650975 : Int) * 1256820589021834098305521 * 1094661409141508676642913896367439336417397143438613 := rfl
  have hBridge23 : ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH3) = N3.frac (72768857012531258863865254423612585911556370380198836441873204297650975) (1375792997016701864145413430604804632633350438675903927639395325886582482373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1375792997016701864145413430604804632633350438675903927639395325886582482373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6878964985083509320727067153024023163166752193379519638196976629432912411865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1375792997016701864145413430604804632633350438675903927639395325886582482373 + (72768857012531258863865254423612585911556370380198836441873204297650975 : Int) * 5) * (6878964985083509320727067153024023163166752193379519638196976629432912411865 : Int) = (1376156841301764520439732756876922695562908220527804921821604691908070737248 : Int) * 5 * 1375792997016701864145413430604804632633350438675903927639395325886582482373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH3)) = N3.frac (1376156841301764520439732756876922695562908220527804921821604691908070737248) (6878964985083509320727067153024023163166752193379519638196976629432912411865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6878964985083509320727067153024023163166752193379519638196976629432912411865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6878964985083509320727067153024023163166752193379519638196976629432912411865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1376156841301764520439732756876922695562908220527804921821604691908070737248 : Int) * 6878964985083509320727067153024023163166752193379519638196976629432912411865 = (1376156841301764520439732756876922695562908220527804921821604691908070737248 : Int) * 6878964985083509320727067153024023163166752193379519638196976629432912411865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH3)) = q11EdgeS003G014082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 2 3 q11EdgeS003G014082F00LogH3 q11EdgeS003G014082F00LogH2 q11EdgeS003G014082F00LogH3_exact hBridge32
theorem q11EdgeS003G014082F00LogH1_exact : hsum (q11EdgeS003G014082F00LogY ^ 2) 1 5 = q11EdgeS003G014082F00LogH1 := by
  have hBridge1 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt2 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge6 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge8 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F00LogH1 = N3.frac (2882515128207135291695758573102286929595328657458433394499887142562804095227156721217882100614962467) (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F00LogH2 = N3.frac (1376156841301764520439732756876922695562908220527804921821604691908070737248) (6878964985083509320727067153024023163166752193379519638196976629432912411865) := rfl
  have hInt19 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6878964985083509320727067153024023163166752193379519638196976629432912411865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (465198963407092509169 : Int) * (1376156841301764520439732756876922695562908220527804921821604691908070737248 : Int) * (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 : Int) = (640186736059159566514376633429266351847857905701657572679227472827673934521294780532232029826912 : Int) * 1256820589021834098305521 * 6878964985083509320727067153024023163166752193379519638196976629432912411865 := rfl
  have hBridge23 : ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH2) = N3.frac (640186736059159566514376633429266351847857905701657572679227472827673934521294780532232029826912) (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 + (640186736059159566514376633429266351847857905701657572679227472827673934521294780532232029826912 : Int) * 3) * (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 : Int) = (2882515128207135291695758573102286929595328657458433394499887142562804095227156721217882100614962467 : Int) * 3 * 8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH2)) = N3.frac (2882515128207135291695758573102286929595328657458433394499887142562804095227156721217882100614962467) (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2882515128207135291695758573102286929595328657458433394499887142562804095227156721217882100614962467 : Int) * 8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 = (2882515128207135291695758573102286929595328657458433394499887142562804095227156721217882100614962467 : Int) * 8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH2)) = q11EdgeS003G014082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 1 4 q11EdgeS003G014082F00LogH2 q11EdgeS003G014082F00LogH1 q11EdgeS003G014082F00LogH2_exact hBridge32
theorem q11EdgeS003G014082F00LogH0_exact : hsum (q11EdgeS003G014082F00LogY ^ 2) 0 6 = q11EdgeS003G014082F00LogH0 := by
  have hBridge1 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt2 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge6 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge8 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082F00LogH0 = N3.frac (10867340227330471936571603722509102200331234145661933774422303983881549620590154774423404475566216995522270985063096558057388) (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082F00LogH1 = N3.frac (2882515128207135291695758573102286929595328657458433394499887142562804095227156721217882100614962467) (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665) := rfl
  have hInt19 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (465198963407092509169 : Int) * (2882515128207135291695758573102286929595328657458433394499887142562804095227156721217882100614962467 : Int) * (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 : Int) = (1340943049647221703157013833971422659055253999755000619671883159224070728225040092443650896932532847823679309635788359923 : Int) * 1256820589021834098305521 * 8645624824413228396387732589406572989730442398658195210781623745269929263877906279312049605755406665 := rfl
  have hBridge23 : ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH1) = N3.frac (1340943049647221703157013833971422659055253999755000619671883159224070728225040092443650896932532847823679309635788359923) (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 + (1340943049647221703157013833971422659055253999755000619671883159224070728225040092443650896932532847823679309635788359923 : Int) * 1) * (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 : Int) = (10867340227330471936571603722509102200331234145661933774422303983881549620590154774423404475566216995522270985063096558057388 : Int) * 1 * 10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH1)) = N3.frac (10867340227330471936571603722509102200331234145661933774422303983881549620590154774423404475566216995522270985063096558057388) (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10867340227330471936571603722509102200331234145661933774422303983881549620590154774423404475566216995522270985063096558057388 : Int) * 10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 = (10867340227330471936571603722509102200331234145661933774422303983881549620590154774423404475566216995522270985063096558057388 : Int) * 10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082F00LogY ^ 2) * q11EdgeS003G014082F00LogH1)) = q11EdgeS003G014082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 0 5 q11EdgeS003G014082F00LogH1 q11EdgeS003G014082F00LogH0 q11EdgeS003G014082F00LogH1_exact hBridge32
theorem q11EdgeS003G014082F00LogP0_exact : (q11EdgeS003G014082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082F00LogP0 := by
  have hBridge1 : q11EdgeS003G014082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082F00LogP1_exact : (q11EdgeS003G014082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082F00LogP1 := by
  have hBridge1 : q11EdgeS003G014082F00LogP1 = N3.frac (465198963407092509169) (1256820589021834098305521) := rfl
  have hBridge2 : q11EdgeS003G014082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt4 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge8 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge10 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (465198963407092509169 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1 * 1256820589021834098305521 := rfl
  have hBridge15 : (q11EdgeS003G014082F00LogP0 * (q11EdgeS003G014082F00LogY ^ 2)) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (465198963407092509169 : Int) * 1256820589021834098305521 = (465198963407092509169 : Int) * 1256820589021834098305521 := rfl
  have hBridge19 : (q11EdgeS003G014082F00LogP0 * (q11EdgeS003G014082F00LogY ^ 2)) = q11EdgeS003G014082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 0 q11EdgeS003G014082F00LogP0 q11EdgeS003G014082F00LogP1 q11EdgeS003G014082F00LogP0_exact hBridge19
theorem q11EdgeS003G014082F00LogP2_exact : (q11EdgeS003G014082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082F00LogP2 := by
  have hBridge1 : q11EdgeS003G014082F00LogP2 = N3.frac (216410075555033395386697894515512349070561) (1579597992989190009585734338192553155003459081441) := rfl
  have hBridge2 : q11EdgeS003G014082F00LogP1 = N3.frac (465198963407092509169) (1256820589021834098305521) := rfl
  have hBridge3 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt4 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge8 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge10 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge9.trans hBridge8
  have hInt11 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1579597992989190009585734338192553155003459081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (465198963407092509169 : Int) * (465198963407092509169 : Int) * (1579597992989190009585734338192553155003459081441 : Int) = (216410075555033395386697894515512349070561 : Int) * 1256820589021834098305521 * 1256820589021834098305521 := rfl
  have hBridge15 : (q11EdgeS003G014082F00LogP1 * (q11EdgeS003G014082F00LogY ^ 2)) = N3.frac (216410075555033395386697894515512349070561) (1579597992989190009585734338192553155003459081441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1579597992989190009585734338192553155003459081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1579597992989190009585734338192553155003459081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216410075555033395386697894515512349070561 : Int) * 1579597992989190009585734338192553155003459081441 = (216410075555033395386697894515512349070561 : Int) * 1579597992989190009585734338192553155003459081441 := rfl
  have hBridge19 : (q11EdgeS003G014082F00LogP1 * (q11EdgeS003G014082F00LogY ^ 2)) = q11EdgeS003G014082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 1 q11EdgeS003G014082F00LogP1 q11EdgeS003G014082F00LogP2 q11EdgeS003G014082F00LogP1_exact hBridge19
theorem q11EdgeS003G014082F00LogP3_exact : (q11EdgeS003G014082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082F00LogP3 := by
  have hBridge1 : q11EdgeS003G014082F00LogP3 = N3.frac (100673742819052105631412259798460247125008196804983082520473809) (1985271279966380756342587922950656035545960228969558337141984597238935761) := rfl
  have hBridge2 : q11EdgeS003G014082F00LogP2 = N3.frac (216410075555033395386697894515512349070561) (1579597992989190009585734338192553155003459081441) := rfl
  have hBridge3 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt4 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge8 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge10 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge9.trans hBridge8
  have hInt11 : (1579597992989190009585734338192553155003459081441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1985271279966380756342587922950656035545960228969558337141984597238935761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (216410075555033395386697894515512349070561 : Int) * (465198963407092509169 : Int) * (1985271279966380756342587922950656035545960228969558337141984597238935761 : Int) = (100673742819052105631412259798460247125008196804983082520473809 : Int) * 1579597992989190009585734338192553155003459081441 * 1256820589021834098305521 := rfl
  have hBridge15 : (q11EdgeS003G014082F00LogP2 * (q11EdgeS003G014082F00LogY ^ 2)) = N3.frac (100673742819052105631412259798460247125008196804983082520473809) (1985271279966380756342587922950656035545960228969558337141984597238935761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1985271279966380756342587922950656035545960228969558337141984597238935761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1985271279966380756342587922950656035545960228969558337141984597238935761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100673742819052105631412259798460247125008196804983082520473809 : Int) * 1985271279966380756342587922950656035545960228969558337141984597238935761 = (100673742819052105631412259798460247125008196804983082520473809 : Int) * 1985271279966380756342587922950656035545960228969558337141984597238935761 := rfl
  have hBridge19 : (q11EdgeS003G014082F00LogP2 * (q11EdgeS003G014082F00LogY ^ 2)) = q11EdgeS003G014082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 2 q11EdgeS003G014082F00LogP2 q11EdgeS003G014082F00LogP3 q11EdgeS003G014082F00LogP2_exact hBridge19
theorem q11EdgeS003G014082F00LogP4_exact : (q11EdgeS003G014082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082F00LogP4 := by
  have hBridge1 : q11EdgeS003G014082F00LogP4 = N3.frac (46833320801735262754341960703374747865701232764997448468100574241315934720556854721) (2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481) := rfl
  have hBridge2 : q11EdgeS003G014082F00LogP3 = N3.frac (100673742819052105631412259798460247125008196804983082520473809) (1985271279966380756342587922950656035545960228969558337141984597238935761) := rfl
  have hBridge3 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt4 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge8 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge10 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge9.trans hBridge8
  have hInt11 : (1985271279966380756342587922950656035545960228969558337141984597238935761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100673742819052105631412259798460247125008196804983082520473809 : Int) * (465198963407092509169 : Int) * (2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481 : Int) = (46833320801735262754341960703374747865701232764997448468100574241315934720556854721 : Int) * 1985271279966380756342587922950656035545960228969558337141984597238935761 * 1256820589021834098305521 := rfl
  have hBridge15 : (q11EdgeS003G014082F00LogP3 * (q11EdgeS003G014082F00LogY ^ 2)) = N3.frac (46833320801735262754341960703374747865701232764997448468100574241315934720556854721) (2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46833320801735262754341960703374747865701232764997448468100574241315934720556854721 : Int) * 2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481 = (46833320801735262754341960703374747865701232764997448468100574241315934720556854721 : Int) * 2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481 := rfl
  have hBridge19 : (q11EdgeS003G014082F00LogP3 * (q11EdgeS003G014082F00LogY ^ 2)) = q11EdgeS003G014082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 3 q11EdgeS003G014082F00LogP3 q11EdgeS003G014082F00LogP4 q11EdgeS003G014082F00LogP3_exact hBridge19
theorem q11EdgeS003G014082F00LogP5_exact : (q11EdgeS003G014082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082F00LogP5 := by
  have hBridge1 : q11EdgeS003G014082F00LogP5 = N3.frac (21786812289879066911747534750529262139710698984859478005005652729526522610725815972604951156294493436849) (3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601) := rfl
  have hBridge2 : q11EdgeS003G014082F00LogP4 = N3.frac (46833320801735262754341960703374747865701232764997448468100574241315934720556854721) (2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481) := rfl
  have hBridge3 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt4 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge8 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge10 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge9.trans hBridge8
  have hInt11 : (2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46833320801735262754341960703374747865701232764997448468100574241315934720556854721 : Int) * (465198963407092509169 : Int) * (3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601 : Int) = (21786812289879066911747534750529262139710698984859478005005652729526522610725815972604951156294493436849 : Int) * 2495129819455477170674670299973036937873143549396304534136110748995650581205744957954415470636481 * 1256820589021834098305521 := rfl
  have hBridge15 : (q11EdgeS003G014082F00LogP4 * (q11EdgeS003G014082F00LogY ^ 2)) = N3.frac (21786812289879066911747534750529262139710698984859478005005652729526522610725815972604951156294493436849) (3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21786812289879066911747534750529262139710698984859478005005652729526522610725815972604951156294493436849 : Int) * 3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601 = (21786812289879066911747534750529262139710698984859478005005652729526522610725815972604951156294493436849 : Int) * 3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601 := rfl
  have hBridge19 : (q11EdgeS003G014082F00LogP4 * (q11EdgeS003G014082F00LogY ^ 2)) = q11EdgeS003G014082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 4 q11EdgeS003G014082F00LogP4 q11EdgeS003G014082F00LogP5 q11EdgeS003G014082F00LogP4_exact hBridge19
theorem q11EdgeS003G014082F00LogP6_exact : (q11EdgeS003G014082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082F00LogP6 := by
  have hBridge1 : q11EdgeS003G014082F00LogP6 = N3.frac (10135202493196645404633441616424424252791558062974764154151244500843175311197308050720244743146537000841074009091661854968481) (3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121) := rfl
  have hBridge2 : q11EdgeS003G014082F00LogP5 = N3.frac (21786812289879066911747534750529262139710698984859478005005652729526522610725815972604951156294493436849) (3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601) := rfl
  have hBridge3 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hInt4 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge8 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge10 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge9.trans hBridge8
  have hInt11 : (3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21786812289879066911747534750529262139710698984859478005005652729526522610725815972604951156294493436849 : Int) * (465198963407092509169 : Int) * (3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121 : Int) = (10135202493196645404633441616424424252791558062974764154151244500843175311197308050720244743146537000841074009091661854968481 : Int) * 3135930529373975386686420406544049286485477313611018405137844762113225266915419836747752041751597247525093017533466311601 * 1256820589021834098305521 := rfl
  have hBridge15 : (q11EdgeS003G014082F00LogP5 * (q11EdgeS003G014082F00LogY ^ 2)) = N3.frac (10135202493196645404633441616424424252791558062974764154151244500843175311197308050720244743146537000841074009091661854968481) (3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10135202493196645404633441616424424252791558062974764154151244500843175311197308050720244743146537000841074009091661854968481 : Int) * 3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121 = (10135202493196645404633441616424424252791558062974764154151244500843175311197308050720244743146537000841074009091661854968481 : Int) * 3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121 := rfl
  have hBridge19 : (q11EdgeS003G014082F00LogP5 * (q11EdgeS003G014082F00LogY ^ 2)) = q11EdgeS003G014082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00LogY ^ 2) 5 q11EdgeS003G014082F00LogP5 q11EdgeS003G014082F00LogP6 q11EdgeS003G014082F00LogP5_exact hBridge19
def q11EdgeS003G014082F00LogPositive : QI := ⟨((145542650393 : Rat) / 68719476736), ((1164341203145 : Rat) / 549755813888)⟩
theorem q11EdgeS003G014082F00LogPositive_exact : logPos q11EdgeS003G014082F00LogArgument q11EdgeS003G014082F00LogK = q11EdgeS003G014082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082F00LogArgument q11EdgeS003G014082F00LogK q11EdgeS003G014082F00LogDown q11EdgeS003G014082F00LogUp q11EdgeS003G014082F00LogY q11EdgeS003G014082F00LogH0 q11EdgeS003G014082F00LogP6 q11EdgeS003G014082F00LogPositive
    q11EdgeS003G014082F00LogDown_exact q11EdgeS003G014082F00LogUp_exact q11EdgeS003G014082F00LogY_exact q11EdgeS003G014082F00LogH0_exact q11EdgeS003G014082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F00LogDown = N3.frac (571324285401) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G014082F00LogUp = N3.frac (1142648570803) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082F00LogY = N3.frac (21568471513) (1121080099289) := rfl
  have hBridge7 : q11EdgeS003G014082F00LogH0 = N3.frac (10867340227330471936571603722509102200331234145661933774422303983881549620590154774423404475566216995522270985063096558057388) (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465) := rfl
  have hBridge8 : q11EdgeS003G014082F00LogP6 = N3.frac (10135202493196645404633441616424424252791558062974764154151244500843175311197308050720244743146537000841074009091661854968481) (3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (571324285401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571324285400 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1121080099289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1121080099288 rfl
  have hInt15 : (0 : Int) * 1121080099289 ≤ (21568471513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21568471513 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G014082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21568471513 : Int) * (10867340227330471936571603722509102200331234145661933774422303983881549620590154774423404475566216995522270985063096558057388 : Int) * (12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385 : Int) = (234391918115256228000790577773662327691049842834842311142120031508175614157994711500412140431726655813098550298399846620029123697188044 : Int) * 1121080099289 * 10865999284280824714868446708675130777672178891662178773802632100722325549861929734330960824669284462674447305753460769697465 := rfl
  have hBridge21 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogH0) = N3.frac (234391918115256228000790577773662327691049842834842311142120031508175614157994711500412140431726655813098550298399846620029123697188044) (12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (234391918115256228000790577773662327691049842834842311142120031508175614157994711500412140431726655813098550298399846620029123697188044 : Int) * (12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385 : Int) = (468783836230512456001581155547324655382099685669684622284240063016351228315989423000824280863453311626197100596799693240058247394376088 : Int) * 1 * 12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogH0)) = N3.frac (468783836230512456001581155547324655382099685669684622284240063016351228315989423000824280863453311626197100596799693240058247394376088) (12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4418515299213877818382468841501643179437351372151281870808680959611589525417777075145570863945882102859622316573384724713908323978930234328923366465606574969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21568471513 : Int) * (10135202493196645404633441616424424252791558062974764154151244500843175311197308050720244743146537000841074009091661854968481 : Int) * (4418515299213877818382468841501643179437351372151281870808680959611589525417777075145570863945882102859622316573384724713908323978930234328923366465606574969 : Int) = (218600826252998422716998743710998867413761030808156660696704657709933931180024048614245157874944085287241161805418211724716419961381753 : Int) * 1121080099289 * 3941302055059351762224365542161677011227211799704436338133675904179044024855206489543095696740155447627580616083181338023081718526036931884649121 := rfl
  have hBridge31 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) = N3.frac (218600826252998422716998743710998867413761030808156660696704657709933931180024048614245157874944085287241161805418211724716419961381753) (4418515299213877818382468841501643179437351372151281870808680959611589525417777075145570863945882102859622316573384724713908323978930234328923366465606574969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1121080099289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (21568471513 : Int) * (21568471513 : Int) * (1256820589021834098305521 : Int) = (465198963407092509169 : Int) * 1121080099289 * 1121080099289 := rfl
  have hBridge36 : (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) = N3.frac (465198963407092509169) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G014082F00LogY ^ 2) = (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogY) := pow_two q11EdgeS003G014082F00LogY
  have hBridge38 : (q11EdgeS003G014082F00LogY ^ 2) = N3.frac (465198963407092509169) (1256820589021834098305521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1256820589021834098305521 - (465198963407092509169 : Int) * 1) * (1256820589021834098305521 : Int) = (1256355390058427005796352 : Int) * 1 * 1256820589021834098305521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2)) = N3.frac (1256355390058427005796352) (1256820589021834098305521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4418515299213877818382468841501643179437351372151281870808680959611589525417777075145570863945882102859622316573384724713908323978930234328923366465606574969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1256820589021834098305521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4416879832103498576969026853040152945548273281534463482760341986749754899512074093576147625437291221296521603003373785629611673862517196951117082196367638528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1256355390058427005796352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (218600826252998422716998743710998867413761030808156660696704657709933931180024048614245157874944085287241161805418211724716419961381753 : Int) * 1256820589021834098305521 * (4416879832103498576969026853040152945548273281534463482760341986749754899512074093576147625437291221296521603003373785629611673862517196951117082196367638528 : Int) = (218600826252998422716998743710998867413761030808156660696704657709933931180024048614245157874944085287241161805418211724716419961381753 : Int) * 4418515299213877818382468841501643179437351372151281870808680959611589525417777075145570863945882102859622316573384724713908323978930234328923366465606574969 * (1256355390058427005796352 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) / ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2))) = N3.frac (218600826252998422716998743710998867413761030808156660696704657709933931180024048614245157874944085287241161805418211724716419961381753) (4416879832103498576969026853040152945548273281534463482760341986749754899512074093576147625437291221296521603003373785629611673862517196951117082196367638528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4416879832103498576969026853040152945548273281534463482760341986749754899512074093576147625437291221296521603003373785629611673862517196951117082196367638528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2208439916051749288484513426520076472774136640767231741380170993374877449756037046788073812718645610648260801501686892814805836931258598475558541098183819264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (218600826252998422716998743710998867413761030808156660696704657709933931180024048614245157874944085287241161805418211724716419961381753 : Int) * (2208439916051749288484513426520076472774136640767231741380170993374877449756037046788073812718645610648260801501686892814805836931258598475558541098183819264 : Int) = (218600826252998422716998743710998867413761030808156660696704657709933931180024048614245157874944085287241161805418211724716419961381753 : Int) * 1 * 4416879832103498576969026853040152945548273281534463482760341986749754899512074093576147625437291221296521603003373785629611673862517196951117082196367638528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) / ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2)))) = N3.frac (218600826252998422716998743710998867413761030808156660696704657709933931180024048614245157874944085287241161805418211724716419961381753) (2208439916051749288484513426520076472774136640767231741380170993374877449756037046788073812718645610648260801501686892814805836931258598475558541098183819264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G014082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G014082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G014082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G014082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1142648570803 : Int) * 549755813888 - (571324285401 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G014082F00LogUp - q11EdgeS003G014082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1142648570802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (571324285401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1142648570802 : Int) = (1 : Int) * 1099511627776 * (571324285401 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G014082F00LogUp - q11EdgeS003G014082F00LogDown) / q11EdgeS003G014082F00LogDown) = N3.frac (1) (1142648570802) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2208439916051749288484513426520076472774136640767231741380170993374877449756037046788073812718645610648260801501686892814805836931258598475558541098183819264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((468783836230512456001581155547324655382099685669684622284240063016351228315989423000824280863453311626197100596799693240058247394376088 : Int) * 2208439916051749288484513426520076472774136640767231741380170993374877449756037046788073812718645610648260801501686892814805836931258598475558541098183819264 - (218600826252998422716998743710998867413761030808156660696704657709933931180024048614245157874944085287241161805418211724716419961381753 : Int) * 12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385) * (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 : Int) = (98159849903411873745814284589597361557434186678925518643951448656346848679606930408986251088684489944284747043818549431525532315327380728428558217355041813781 : Int) * 12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385 * 2208439916051749288484513426520076472774136640767231741380170993374877449756037046788073812718645610648260801501686892814805836931258598475558541098183819264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) / ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2))))) = N3.frac (98159849903411873745814284589597361557434186678925518643951448656346848679606930408986251088684489944284747043818549431525532315327380728428558217355041813781) (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G014082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((98159849903411873745814284589597361557434186678925518643951448656346848679606930408986251088684489944284747043818549431525532315327380728428558217355041813781 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920) * (243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000 : Int) = (515202657482657344971844400082189970869037927115146913151271183016590857267224674693441772172779265027063361319589016019486169844100460712079149913174497878126483509990995717 : Int) * 2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) / ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2))))) + ((q11EdgeS003G014082F00LogK : Rat) * L2.lo)) = N3.frac (515202657482657344971844400082189970869037927115146913151271183016590857267224674693441772172779265027063361319589016019486169844100460712079149913174497878126483509990995717) (243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2208439916051749288484513426520076472774136640767231741380170993374877449756037046788073812718645610648260801501686892814805836931258598475558541098183819264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((468783836230512456001581155547324655382099685669684622284240063016351228315989423000824280863453311626197100596799693240058247394376088 : Int) * 2208439916051749288484513426520076472774136640767231741380170993374877449756037046788073812718645610648260801501686892814805836931258598475558541098183819264 + (218600826252998422716998743710998867413761030808156660696704657709933931180024048614245157874944085287241161805418211724716419961381753 : Int) * 12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385) * (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 : Int) = (98159849903411873746319252498241787913910453776897926027677236637513690565816318168296198469710345496583653358509670268539059399097896797512653147465833663211 : Int) * 12181655556495749908303523350734720869877786096157605353980723067567323376058193706804894953307010746003654400017288340647800424691602385 * 2208439916051749288484513426520076472774136640767231741380170993374877449756037046788073812718645610648260801501686892814805836931258598475558541098183819264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) / ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2))))) = N3.frac (98159849903411873746319252498241787913910453776897926027677236637513690565816318168296198469710345496583653358509670268539059399097896797512653147465833663211) (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1142648570802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((98159849903411873746319252498241787913910453776897926027677236637513690565816318168296198469710345496583653358509670268539059399097896797512653147465833663211 : Int) * 1142648570802 + (1 : Int) * 2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920) * (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 : Int) = (98159849905644185734640785350259222863584180228431313240472134824479950149374054794575718527888907052942866508444870624573651623425764969390427787654019304171 : Int) * 2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 * 1142648570802 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) / ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2))))) + ((q11EdgeS003G014082F00LogUp - q11EdgeS003G014082F00LogDown) / q11EdgeS003G014082F00LogDown)) = N3.frac (98159849905644185734640785350259222863584180228431313240472134824479950149374054794575718527888907052942866508444870624573651623425764969390427787654019304171) (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G014082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((98159849905644185734640785350259222863584180228431313240472134824479950149374054794575718527888907052942866508444870624573651623425764969390427787654019304171 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920) * (243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000 : Int) = (515202657482870234833569133918343113091513821334774089395499838796276026435091325930703870275597666885944243127459540257495083168962152122579215887912217274155747039282645243 : Int) * 2550748103039770428199613007630688326054127820086152661294097497347983454468222789040225253690035680298741225734448361201100741655603681239270114968402311249920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) / ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2))))) + ((q11EdgeS003G014082F00LogUp - q11EdgeS003G014082F00LogDown) / q11EdgeS003G014082F00LogDown)) + ((q11EdgeS003G014082F00LogK : Rat) * L2.hi)) = N3.frac (515202657482870234833569133918343113091513821334774089395499838796276026435091325930703870275597666885944243127459540257495083168962152122579215887912217274155747039282645243) (243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2328682406288 : Int) * 243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000 ≤ (515202657482657344971844400082189970869037927115146913151271183016590857267224674693441772172779265027063361319589016019486169844100460712079149913174497878126483509990995717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220239631464167229754585729132480259615637315188274249432234915916012224225531464881067887767370709399959566734606631100870317673220813491916828844601453285021659901714235392 rfl
  have hInt114 : (515202657482657344971844400082189970869037927115146913151271183016590857267224674693441772172779265027063361319589016019486169844100460712079149913174497878126483509990995717 : Int) * 1099511627776 < ((2328682406288 : Int)+1) * 243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23018663884931970322434249164818965815244930837397963291887846511125480096160314164058574567265566873647804188859895045169715825123958965136366628917138714978340098285764607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) / ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2))))) + ((q11EdgeS003G014082F00LogK : Rat) * L2.lo))) = N3.frac (2328682406288) 1099511627776 := root129_rdn_cert (2328682406288 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2328682406290 : Int)-1) * 243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000 < (515202657482870234833569133918343113091513821334774089395499838796276026435091325930703870275597666885944243127459540257495083168962152122579215887912217274155747039282645243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211056214517037688706652033886885820528220869300889478574142938055863615091973556414803866617757031384337988994782443970404896998400999074125581165145995306953886478073069567 rfl
  have hInt118 : (515202657482870234833569133918343113091513821334774089395499838796276026435091325930703870275597666885944243127459540257495083168962152122579215887912217274155747039282645243 : Int) * 1099511627776 ≤ (2328682406290 : Int) * 243258295349099200077019978297299225430882246025672212724122762427137704321691779045126462334636276273607370923466526146040033498344772457053195473518592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32202080832061511370367944410413404902661376724782734149979824371274089229718222630322595716879244889269381928684082175635136499943773382927614308372596693046113521926930432 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) / ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2))))) + ((q11EdgeS003G014082F00LogUp - q11EdgeS003G014082F00LogDown) / q11EdgeS003G014082F00LogDown)) + ((q11EdgeS003G014082F00LogK : Rat) * L2.hi))) = N3.frac (2328682406290) 1099511627776 := root129_rup_cert (2328682406290 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G014082F00LogPositive.lo = N3.frac (145542650393) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G014082F00LogPositive.hi = N3.frac (1164341203145) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2328682406288 : Int) * 68719476736 = (145542650393 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) / ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2))))) + ((q11EdgeS003G014082F00LogK : Rat) * L2.lo))) = q11EdgeS003G014082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2328682406290 : Int) * 549755813888 = (1164341203145 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082F00LogY * q11EdgeS003G014082F00LogP6) / ((1 : Rat) - (q11EdgeS003G014082F00LogY ^ 2))))) + ((q11EdgeS003G014082F00LogUp - q11EdgeS003G014082F00LogDown) / q11EdgeS003G014082F00LogDown)) + ((q11EdgeS003G014082F00LogK : Rat) * L2.hi))) = q11EdgeS003G014082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G014082F00LogValue : QI := ⟨((145542650393 : Rat) / 68719476736), ((1164341203145 : Rat) / 549755813888)⟩
theorem q11EdgeS003G014082F00LogValue_exact : logI q11EdgeS003G014082F00LogArgument = q11EdgeS003G014082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082F00LogArgument q11EdgeS003G014082F00LogK q11EdgeS003G014082F00LogPositive q11EdgeS003G014082F00LogValue q11EdgeS003G014082F00LogK_exact q11EdgeS003G014082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F00LogArgument = N3.frac (341986722664295123262823323481470953372521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (341986722664295123262823323481470953372521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341986722664295123262823323481470953372520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082F00LogPositive.lo = N3.frac (145542650393) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G014082F00LogPositive.hi = N3.frac (1164341203145) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G014082F00LogValue.lo = N3.frac (145542650393) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G014082F00LogValue.hi = N3.frac (1164341203145) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (145542650393 : Int) * 68719476736 = (145542650393 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G014082F00LogPositive.lo = q11EdgeS003G014082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1164341203145 : Int) * 549755813888 = (1164341203145 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G014082F00LogPositive.hi = q11EdgeS003G014082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082F00AtanMagnitude : Rat := ((582265198338612375789 : Rat) / 54350358490000000000)
def q11EdgeS003G014082F00AtanReduced : Rat := ((54350358490000000000 : Rat) / 582265198338612375789)
def q11EdgeS003G014082F00AtanRatio : Rat := ((54350358490000000000 : Rat) / 582265198338612375789)
def q11EdgeS003G014082F00AtanDown : Rat := ((102631672481 : Rat) / 1099511627776)
def q11EdgeS003G014082F00AtanUp : Rat := ((51315836241 : Rat) / 549755813888)
def q11EdgeS003G014082F00AtanIndex : Nat := 0
theorem q11EdgeS003G014082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082F00AtanArgument = q11EdgeS003G014082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082F00AtanArgument = N3.frac (582265198338612375789) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (582265198338612375789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 582265198338612375789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082F00AtanMagnitude = N3.frac (582265198338612375789) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (582265198338612375789 : Int) * 54350358490000000000 = (582265198338612375789 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082F00AtanArgument = q11EdgeS003G014082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082F00AtanMagnitude = q11EdgeS003G014082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G014082F00AtanMagnitude = N3.frac (582265198338612375789) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (582265198338612375789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 527914839848612375788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (582265198338612375789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (582265198338612375789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (582265198338612375789 : Int) = (54350358490000000000 : Int) * 1 * (582265198338612375789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082F00AtanMagnitude) = N3.frac (54350358490000000000) (582265198338612375789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082F00AtanReduced = N3.frac (54350358490000000000) (582265198338612375789) := rfl
  have hInt14 : (582265198338612375789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (582265198338612375789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 582265198338612375789 = (54350358490000000000 : Int) * 582265198338612375789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082F00AtanMagnitude) = q11EdgeS003G014082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082F00AtanIndex_exact : atIdx q11EdgeS003G014082F00AtanReduced = q11EdgeS003G014082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G014082F00AtanReduced = N3.frac (54350358490000000000) (582265198338612375789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (582265198338612375789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582265198338612375788 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (54350358490000000000 : Int) * 8 < (1 : Int) * 582265198338612375789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147462330418612375788 rfl
  have hBridge13 : q11EdgeS003G014082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G014082F00AtanIndex]
theorem q11EdgeS003G014082F00AtanRatio_exact : (q11EdgeS003G014082F00AtanReduced - (q11EdgeS003G014082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082F00AtanReduced * ((q11EdgeS003G014082F00AtanIndex : Rat) / 4)) = q11EdgeS003G014082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G014082F00AtanReduced = N3.frac (54350358490000000000) (582265198338612375789) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G014082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G014082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G014082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (582265198338612375789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (582265198338612375789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 1 - (0 : Int) * 582265198338612375789) * (582265198338612375789 : Int) = (54350358490000000000 : Int) * 582265198338612375789 * 1 := rfl
  have hBridge16 : (q11EdgeS003G014082F00AtanReduced - ((q11EdgeS003G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (54350358490000000000) (582265198338612375789) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (582265198338612375789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 582265198338612375789 * 1 := rfl
  have hBridge22 : (q11EdgeS003G014082F00AtanReduced * ((q11EdgeS003G014082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082F00AtanReduced * ((q11EdgeS003G014082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (582265198338612375789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (582265198338612375789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54350358490000000000 : Int) * 1 * (582265198338612375789 : Int) = (54350358490000000000 : Int) * 582265198338612375789 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082F00AtanReduced - ((q11EdgeS003G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082F00AtanReduced * ((q11EdgeS003G014082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54350358490000000000) (582265198338612375789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082F00AtanRatio = N3.frac (54350358490000000000) (582265198338612375789) := rfl
  have hInt35 : (582265198338612375789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (582265198338612375789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54350358490000000000 : Int) * 582265198338612375789 = (54350358490000000000 : Int) * 582265198338612375789 := rfl
  have hBridge38 : ((q11EdgeS003G014082F00AtanReduced - ((q11EdgeS003G014082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082F00AtanReduced * ((q11EdgeS003G014082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082F00AtanDown_exact : rdn q11EdgeS003G014082F00AtanRatio = q11EdgeS003G014082F00AtanDown := by
  have hBridge1 : q11EdgeS003G014082F00AtanRatio = N3.frac (54350358490000000000) (582265198338612375789) := rfl
  have hInt2 : 0 < (582265198338612375789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102631672481 : Int) * 582265198338612375789 ≤ (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576070730250058037491 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 < ((102631672481 : Int)+1) * 582265198338612375789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6194468088554338297 rfl
  have hBridge5 : (rdn q11EdgeS003G014082F00AtanRatio) = N3.frac (102631672481) 1099511627776 := root129_rdn_cert (102631672481 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102631672481 : Int) * 1099511627776 = (102631672481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082F00AtanRatio) = q11EdgeS003G014082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082F00AtanUp_exact : rup q11EdgeS003G014082F00AtanRatio = q11EdgeS003G014082F00AtanUp := by
  have hBridge1 : q11EdgeS003G014082F00AtanRatio = N3.frac (54350358490000000000) (582265198338612375789) := rfl
  have hInt2 : 0 < (582265198338612375789 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102631672482 : Int)-1) * 582265198338612375789 < (54350358490000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576070730250058037490 rfl
  have hInt4 : (54350358490000000000 : Int) * 1099511627776 ≤ (102631672482 : Int) * 582265198338612375789 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6194468088554338298 rfl
  have hBridge5 : (rup q11EdgeS003G014082F00AtanRatio) = N3.frac (102631672482) 1099511627776 := root129_rup_cert (102631672482 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082F00AtanUp = N3.frac (51315836241) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102631672482 : Int) * 549755813888 = (51315836241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082F00AtanRatio) = q11EdgeS003G014082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082F00AtanH0 : Rat := ((8921644599384353528595488743472372266665795739216802112454229985343083625075312880748208418300556499067981512236198326609413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G014082F00AtanH1 : Rat := ((2454247564870267374222362104981334005661740747808646202522214190865159434809492507171431543470286907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G014082F00AtanH2 : Rat := ((1216856071109904252140212215003976939765013488288897751982667854384302741893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G014082F00AtanH3 : Rat := ((143715139292063083547171727663228343004990569520575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G014082F00AtanH4 : Rat := ((13203384673994695647509687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G014082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082F00AtanP1 : Rat := ((10533260196247252695361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G014082F00AtanP2 : Rat := ((110949570361846712364860604196875279470920321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G014082F00AtanP3 : Rat := ((1168660693283173872727358750985185199678141358219978115386517330881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G014082F00AtanP4 : Rat := ((12309807163478374416522977540425179268925575834600058335286557178620748389055066730743041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G014082F00AtanP5 : Rat := ((129662401818546059148890378080682573600197539537165742137965786530291427104888880010652387190325971329543732801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G014082F00AtanP6 : Rat := ((1365767816025108597762285198167332308606568281193275277569239553847555572853176460243739874427271147195357285669462985701372436236161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G014082F00AtanH6_exact : hsum (-q11EdgeS003G014082F00AtanDown ^ 2) 6 0 = q11EdgeS003G014082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge8 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (-10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082F00AtanH5_exact : hsum (-q11EdgeS003G014082F00AtanDown ^ 2) 5 1 = q11EdgeS003G014082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge8 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (-10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10533260196247252695361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH6)) = q11EdgeS003G014082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F00AtanDown ^ 2) 5 0 q11EdgeS003G014082F00AtanH6 q11EdgeS003G014082F00AtanH5 q11EdgeS003G014082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b165e97b9898c429 : q11EdgeS003G014082F00AtanH4 = N3.frac (13203384673994695647509687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanH4_exact : hsum (-q11EdgeS003G014082F00AtanDown ^ 2) 4 2 = q11EdgeS003G014082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge8 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (-10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F00AtanH4 = N3.frac (13203384673994695647509687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b165e97b9898c429
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10533260196247252695361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10533260196247252695361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH5) = N3.frac (-10533260196247252695361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10533260196247252695361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13203384673994695647509687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH5)) = N3.frac (13203384673994695647509687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13203384673994695647509687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13203384673994695647509687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH5)) = q11EdgeS003G014082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F00AtanDown ^ 2) 4 1 q11EdgeS003G014082F00AtanH5 q11EdgeS003G014082F00AtanH4 q11EdgeS003G014082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d42db9447f837fb7 : q11EdgeS003G014082F00AtanH3 = N3.frac (143715139292063083547171727663228343004990569520575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanH3_exact : hsum (-q11EdgeS003G014082F00AtanDown ^ 2) 3 3 = q11EdgeS003G014082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge8 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (-10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F00AtanH3 = N3.frac (143715139292063083547171727663228343004990569520575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d42db9447f837fb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F00AtanH4 = N3.frac (13203384673994695647509687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b165e97b9898c429
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10533260196247252695361 : Int) * (13203384673994695647509687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-139074686242329336427581539383382277278107462007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH4) = N3.frac (-139074686242329336427581539383382277278107462007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-139074686242329336427581539383382277278107462007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143715139292063083547171727663228343004990569520575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH4)) = N3.frac (143715139292063083547171727663228343004990569520575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143715139292063083547171727663228343004990569520575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143715139292063083547171727663228343004990569520575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH4)) = q11EdgeS003G014082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F00AtanDown ^ 2) 3 2 q11EdgeS003G014082F00AtanH4 q11EdgeS003G014082F00AtanH3 q11EdgeS003G014082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_75f8014ac9ef3a84 : q11EdgeS003G014082F00AtanH2 = N3.frac (1216856071109904252140212215003976939765013488288897751982667854384302741893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanH2_exact : hsum (-q11EdgeS003G014082F00AtanDown ^ 2) 2 4 = q11EdgeS003G014082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge8 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (-10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F00AtanH2 = N3.frac (1216856071109904252140212215003976939765013488288897751982667854384302741893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_75f8014ac9ef3a84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F00AtanH3 = N3.frac (143715139292063083547171727663228343004990569520575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d42db9447f837fb7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10533260196247252695361 : Int) * (143715139292063083547171727663228343004990569520575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1513788956303217652202590602173118340686570449181237199121048622296552575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH3) = N3.frac (-1513788956303217652202590602173118340686570449181237199121048622296552575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1513788956303217652202590602173118340686570449181237199121048622296552575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216856071109904252140212215003976939765013488288897751982667854384302741893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH3)) = N3.frac (1216856071109904252140212215003976939765013488288897751982667854384302741893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216856071109904252140212215003976939765013488288897751982667854384302741893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216856071109904252140212215003976939765013488288897751982667854384302741893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH3)) = q11EdgeS003G014082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F00AtanDown ^ 2) 2 3 q11EdgeS003G014082F00AtanH3 q11EdgeS003G014082F00AtanH2 q11EdgeS003G014082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1c53e7fb7adebd6a : q11EdgeS003G014082F00AtanH1 = N3.frac (2454247564870267374222362104981334005661740747808646202522214190865159434809492507171431543470286907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanH1_exact : hsum (-q11EdgeS003G014082F00AtanDown ^ 2) 1 5 = q11EdgeS003G014082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge8 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (-10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F00AtanH1 = N3.frac (2454247564870267374222362104981334005661740747808646202522214190865159434809492507171431543470286907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c53e7fb7adebd6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F00AtanH2 = N3.frac (1216856071109904252140212215003976939765013488288897751982667854384302741893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_75f8014ac9ef3a84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10533260196247252695361 : Int) * (1216856071109904252140212215003976939765013488288897751982667854384302741893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12817461618383770943887965644498686704382975513287746766618866169504348467147328105089666941458373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH2) = N3.frac (-12817461618383770943887965644498686704382975513287746766618866169504348467147328105089666941458373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12817461618383770943887965644498686704382975513287746766618866169504348467147328105089666941458373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454247564870267374222362104981334005661740747808646202522214190865159434809492507171431543470286907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH2)) = N3.frac (2454247564870267374222362104981334005661740747808646202522214190865159434809492507171431543470286907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454247564870267374222362104981334005661740747808646202522214190865159434809492507171431543470286907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454247564870267374222362104981334005661740747808646202522214190865159434809492507171431543470286907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH2)) = q11EdgeS003G014082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F00AtanDown ^ 2) 1 4 q11EdgeS003G014082F00AtanH2 q11EdgeS003G014082F00AtanH1 q11EdgeS003G014082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d4e9e058a0ca0b03 : q11EdgeS003G014082F00AtanH0 = N3.frac (8921644599384353528595488743472372266665795739216802112454229985343083625075312880748208418300556499067981512236198326609413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanH0_exact : hsum (-q11EdgeS003G014082F00AtanDown ^ 2) 0 6 = q11EdgeS003G014082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge8 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (-10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082F00AtanH0 = N3.frac (8921644599384353528595488743472372266665795739216802112454229985343083625075312880748208418300556499067981512236198326609413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4e9e058a0ca0b03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082F00AtanH1 = N3.frac (2454247564870267374222362104981334005661740747808646202522214190865159434809492507171431543470286907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c53e7fb7adebd6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10533260196247252695361 : Int) * (2454247564870267374222362104981334005661740747808646202522214190865159434809492507171431543470286907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25851228186784734562271187518063877886634832936457359504004685070260385213041858643512730815121086857422978649371737938427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH1) = N3.frac (-25851228186784734562271187518063877886634832936457359504004685070260385213041858643512730815121086857422978649371737938427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25851228186784734562271187518063877886634832936457359504004685070260385213041858643512730815121086857422978649371737938427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8921644599384353528595488743472372266665795739216802112454229985343083625075312880748208418300556499067981512236198326609413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH1)) = N3.frac (8921644599384353528595488743472372266665795739216802112454229985343083625075312880748208418300556499067981512236198326609413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8921644599384353528595488743472372266665795739216802112454229985343083625075312880748208418300556499067981512236198326609413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8921644599384353528595488743472372266665795739216802112454229985343083625075312880748208418300556499067981512236198326609413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082F00AtanDown ^ 2)) * q11EdgeS003G014082F00AtanH1)) = q11EdgeS003G014082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082F00AtanDown ^ 2) 0 5 q11EdgeS003G014082F00AtanH1 q11EdgeS003G014082F00AtanH0 q11EdgeS003G014082F00AtanH1_exact hBridge33
theorem q11EdgeS003G014082F00AtanP0_exact : (q11EdgeS003G014082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G014082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ddaa460d04742d5d : q11EdgeS003G014082F00AtanP1 = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanP1_exact : (q11EdgeS003G014082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G014082F00AtanP1 = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ddaa460d04742d5d
  have hBridge2 : q11EdgeS003G014082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge10 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10533260196247252695361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F00AtanP0 * (q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10533260196247252695361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10533260196247252695361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F00AtanP0 * (q11EdgeS003G014082F00AtanDown ^ 2)) = q11EdgeS003G014082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00AtanDown ^ 2) 0 q11EdgeS003G014082F00AtanP0 q11EdgeS003G014082F00AtanP1 q11EdgeS003G014082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3f74b1d1c9d981e4 : q11EdgeS003G014082F00AtanP2 = N3.frac (110949570361846712364860604196875279470920321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanP2_exact : (q11EdgeS003G014082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G014082F00AtanP2 = N3.frac (110949570361846712364860604196875279470920321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f74b1d1c9d981e4
  have hBridge2 : q11EdgeS003G014082F00AtanP1 = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ddaa460d04742d5d
  have hBridge3 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge10 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10533260196247252695361 : Int) * (10533260196247252695361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (110949570361846712364860604196875279470920321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F00AtanP1 * (q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (110949570361846712364860604196875279470920321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110949570361846712364860604196875279470920321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (110949570361846712364860604196875279470920321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F00AtanP1 * (q11EdgeS003G014082F00AtanDown ^ 2)) = q11EdgeS003G014082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00AtanDown ^ 2) 1 q11EdgeS003G014082F00AtanP1 q11EdgeS003G014082F00AtanP2 q11EdgeS003G014082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e866bf976b88eb50 : q11EdgeS003G014082F00AtanP3 = N3.frac (1168660693283173872727358750985185199678141358219978115386517330881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanP3_exact : (q11EdgeS003G014082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G014082F00AtanP3 = N3.frac (1168660693283173872727358750985185199678141358219978115386517330881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e866bf976b88eb50
  have hBridge2 : q11EdgeS003G014082F00AtanP2 = N3.frac (110949570361846712364860604196875279470920321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f74b1d1c9d981e4
  have hBridge3 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge10 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110949570361846712364860604196875279470920321 : Int) * (10533260196247252695361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1168660693283173872727358750985185199678141358219978115386517330881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F00AtanP2 * (q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (1168660693283173872727358750985185199678141358219978115386517330881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1168660693283173872727358750985185199678141358219978115386517330881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1168660693283173872727358750985185199678141358219978115386517330881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F00AtanP2 * (q11EdgeS003G014082F00AtanDown ^ 2)) = q11EdgeS003G014082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00AtanDown ^ 2) 2 q11EdgeS003G014082F00AtanP2 q11EdgeS003G014082F00AtanP3 q11EdgeS003G014082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9de5398f87a46634 : q11EdgeS003G014082F00AtanP4 = N3.frac (12309807163478374416522977540425179268925575834600058335286557178620748389055066730743041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanP4_exact : (q11EdgeS003G014082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G014082F00AtanP4 = N3.frac (12309807163478374416522977540425179268925575834600058335286557178620748389055066730743041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9de5398f87a46634
  have hBridge2 : q11EdgeS003G014082F00AtanP3 = N3.frac (1168660693283173872727358750985185199678141358219978115386517330881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e866bf976b88eb50
  have hBridge3 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge10 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1168660693283173872727358750985185199678141358219978115386517330881 : Int) * (10533260196247252695361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12309807163478374416522977540425179268925575834600058335286557178620748389055066730743041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F00AtanP3 * (q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (12309807163478374416522977540425179268925575834600058335286557178620748389055066730743041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12309807163478374416522977540425179268925575834600058335286557178620748389055066730743041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12309807163478374416522977540425179268925575834600058335286557178620748389055066730743041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F00AtanP3 * (q11EdgeS003G014082F00AtanDown ^ 2)) = q11EdgeS003G014082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00AtanDown ^ 2) 3 q11EdgeS003G014082F00AtanP3 q11EdgeS003G014082F00AtanP4 q11EdgeS003G014082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d3dad6b8b466d4e : q11EdgeS003G014082F00AtanP5 = N3.frac (129662401818546059148890378080682573600197539537165742137965786530291427104888880010652387190325971329543732801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanP5_exact : (q11EdgeS003G014082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G014082F00AtanP5 = N3.frac (129662401818546059148890378080682573600197539537165742137965786530291427104888880010652387190325971329543732801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d3dad6b8b466d4e
  have hBridge2 : q11EdgeS003G014082F00AtanP4 = N3.frac (12309807163478374416522977540425179268925575834600058335286557178620748389055066730743041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9de5398f87a46634
  have hBridge3 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge10 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12309807163478374416522977540425179268925575834600058335286557178620748389055066730743041 : Int) * (10533260196247252695361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (129662401818546059148890378080682573600197539537165742137965786530291427104888880010652387190325971329543732801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F00AtanP4 * (q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (129662401818546059148890378080682573600197539537165742137965786530291427104888880010652387190325971329543732801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129662401818546059148890378080682573600197539537165742137965786530291427104888880010652387190325971329543732801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (129662401818546059148890378080682573600197539537165742137965786530291427104888880010652387190325971329543732801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F00AtanP4 * (q11EdgeS003G014082F00AtanDown ^ 2)) = q11EdgeS003G014082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00AtanDown ^ 2) 4 q11EdgeS003G014082F00AtanP4 q11EdgeS003G014082F00AtanP5 q11EdgeS003G014082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d7a6009074d957ab : q11EdgeS003G014082F00AtanP6 = N3.frac (1365767816025108597762285198167332308606568281193275277569239553847555572853176460243739874427271147195357285669462985701372436236161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanP6_exact : (q11EdgeS003G014082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G014082F00AtanP6 = N3.frac (1365767816025108597762285198167332308606568281193275277569239553847555572853176460243739874427271147195357285669462985701372436236161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d7a6009074d957ab
  have hBridge2 : q11EdgeS003G014082F00AtanP5 = N3.frac (129662401818546059148890378080682573600197539537165742137965786530291427104888880010652387190325971329543732801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d3dad6b8b466d4e
  have hBridge3 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102631672481 : Int) * (102631672481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10533260196247252695361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082F00AtanDown ^ 2) = (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanDown) := pow_two q11EdgeS003G014082F00AtanDown
  have hBridge10 : (q11EdgeS003G014082F00AtanDown ^ 2) = N3.frac (10533260196247252695361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129662401818546059148890378080682573600197539537165742137965786530291427104888880010652387190325971329543732801 : Int) * (10533260196247252695361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1365767816025108597762285198167332308606568281193275277569239553847555572853176460243739874427271147195357285669462985701372436236161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082F00AtanP5 * (q11EdgeS003G014082F00AtanDown ^ 2)) = N3.frac (1365767816025108597762285198167332308606568281193275277569239553847555572853176460243739874427271147195357285669462985701372436236161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1365767816025108597762285198167332308606568281193275277569239553847555572853176460243739874427271147195357285669462985701372436236161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1365767816025108597762285198167332308606568281193275277569239553847555572853176460243739874427271147195357285669462985701372436236161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082F00AtanP5 * (q11EdgeS003G014082F00AtanDown ^ 2)) = q11EdgeS003G014082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082F00AtanDown ^ 2) 5 q11EdgeS003G014082F00AtanP5 q11EdgeS003G014082F00AtanP6 q11EdgeS003G014082F00AtanP5_exact hBridge19
def q11EdgeS003G014082F00AtanSeries : QI := ⟨((1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923 : Rat) / (3465 * 2 ^ 520)), ((1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G014082F00AtanShifted : QI := ⟨((1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923 : Rat) / (3465 * 2 ^ 520)), ((1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G014082F00AtanPositive : QI := ⟨((335215517880401449866919115667071645963848945080592951836340402619531026585072212338595309672052840579463988791580077483953345104673421434143002841935059600975241194403057639 : Rat) / (66089630126953125 * 2 ^ 520)), ((335215517880609190283073007299817193399595391509812339568074474486395536942768181445679246558383934580602720831854079637035773256568654244807368341077687279824965439857307673 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS003G014082F00AtanValue : QI := ⟨((812386839269 : Rat) / 549755813888), ((406193419635 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_26d6428f8b18942f : q11EdgeS003G014082F00AtanSeries.lo = N3.frac (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4311f383e4839e2 : q11EdgeS003G014082F00AtanSeries.hi = N3.frac (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanSeries_exact : atser q11EdgeS003G014082F00AtanRatio = q11EdgeS003G014082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082F00AtanRatio q11EdgeS003G014082F00AtanDown q11EdgeS003G014082F00AtanUp q11EdgeS003G014082F00AtanH0 q11EdgeS003G014082F00AtanP6 q11EdgeS003G014082F00AtanSeries
    q11EdgeS003G014082F00AtanDown_exact q11EdgeS003G014082F00AtanUp_exact q11EdgeS003G014082F00AtanH0_exact q11EdgeS003G014082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F00AtanDown = N3.frac (102631672481) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082F00AtanUp = N3.frac (51315836241) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G014082F00AtanH0 = N3.frac (8921644599384353528595488743472372266665795739216802112454229985343083625075312880748208418300556499067981512236198326609413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4e9e058a0ca0b03
  have hBridge7 : q11EdgeS003G014082F00AtanP6 = N3.frac (1365767816025108597762285198167332308606568281193275277569239553847555572853176460243739874427271147195357285669462985701372436236161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d7a6009074d957ab
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (102631672481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102631672481 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G014082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (102631672481 : Int) * (8921644599384353528595488743472372266665795739216802112454229985343083625075312880748208418300556499067981512236198326609413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (915643306515897425582728868654178737144551542192544121857591462958780789027323710535550736614549761232381060317588600569137542227663653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanH0) = N3.frac (915643306515897425582728868654178737144551542192544121857591462958780789027323710535550736614549761232381060317588600569137542227663653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (102631672481 : Int) * (1365767816025108597762285198167332308606568281193275277569239553847555572853176460243739874427271147195357285669462985701372436236161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (140171035179379608877996023952423830930398933320791340147160559690712886955513541168234428222779759833535050666605479971655641947990732120785441 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanP6) = N3.frac (140171035179379608877996023952423830930398933320791340147160559690712886955513541168234428222779759833535050666605479971655641947990732120785441) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (140171035179379608877996023952423830930398933320791340147160559690712886955513541168234428222779759833535050666605479971655641947990732120785441 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10782387321490739144461232611724910071569148716983949242089273822362529765808733936018032940213827679502696205123498459358126303691594778521957 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanP6) / (13 : Rat)) = N3.frac (10782387321490739144461232611724910071569148716983949242089273822362529765808733936018032940213827679502696205123498459358126303691594778521957) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((915643306515897425582728868654178737144551542192544121857591462958780789027323710535550736614549761232381060317588600569137542227663653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (10782387321490739144461232611724910071569148716983949242089273822362529765808733936018032940213827679502696205123498459358126303691594778521957 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanH0) - ((q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanP6) / (13 : Rat))) = N3.frac (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((915643306515897425582728868654178737144551542192544121857591462958780789027323710535550736614549761232381060317588600569137542227663653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (10782387321490739144461232611724910071569148716983949242089273822362529765808733936018032940213827679502696205123498459358126303691594778521957 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1106944834804417782523761195380641509361043831756484602170649282544224892254831557656260348250126155389893916685110561234740809173845427134489402389282808401933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanH0) + ((q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanP6) / (13 : Rat))) = N3.frac (1106944834804417782523761195380641509361043831756484602170649282544224892254831557656260348250126155389893916685110561234740809173845427134489402389282808401933) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51315836241 : Int) * 1099511627776 - (102631672481 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G014082F00AtanUp - q11EdgeS003G014082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1106944834804417782523761195380641509361043831756484602170649282544224892254831557656260348250126155389893916685110561234740809173845427134489402389282808401933 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanH0) + ((q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G014082F00AtanUp - q11EdgeS003G014082F00AtanDown)) = N3.frac (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G014082F00AtanSeries.lo = N3.frac (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26d6428f8b18942f
  have hBridge52 : q11EdgeS003G014082F00AtanSeries.hi = N3.frac (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4311f383e4839e2
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanH0) - ((q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanP6) / (13 : Rat))) = q11EdgeS003G014082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanH0) + ((q11EdgeS003G014082F00AtanDown * q11EdgeS003G014082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G014082F00AtanUp - q11EdgeS003G014082F00AtanDown)) = q11EdgeS003G014082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6ae89e708efdabf0 : q11EdgeS003G014082F00AtanShifted.lo = N3.frac (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1ef0a44aab40cbf : q11EdgeS003G014082F00AtanShifted.hi = N3.frac (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanShifted_exact : atanS q11EdgeS003G014082F00AtanReduced = q11EdgeS003G014082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082F00AtanReduced q11EdgeS003G014082F00AtanRatio q11EdgeS003G014082F00AtanIndex q11EdgeS003G014082F00AtanSeries q11EdgeS003G014082F00AtanShifted
    q11EdgeS003G014082F00AtanIndex_exact q11EdgeS003G014082F00AtanRatio_exact q11EdgeS003G014082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F00AtanSeries.lo = N3.frac (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26d6428f8b18942f
  have hBridge5 : q11EdgeS003G014082F00AtanSeries.hi = N3.frac (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4311f383e4839e2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G014082F00AtanSeries.lo) = N3.frac (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G014082F00AtanSeries.hi) = N3.frac (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G014082F00AtanShifted.lo = N3.frac (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ae89e708efdabf0
  have hBridge17 : q11EdgeS003G014082F00AtanShifted.hi = N3.frac (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ef0a44aab40cbf
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G014082F00AtanSeries.lo) = q11EdgeS003G014082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G014082F00AtanSeries.hi) = q11EdgeS003G014082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G014082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c4321dfeba1d8b88 : q11EdgeS003G014082F00AtanPositive.lo = N3.frac (335215517880401449866919115667071645963848945080592951836340402619531026585072212338595309672052840579463988791580077483953345104673421434143002841935059600975241194403057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56cfbe672c1f2d00 : q11EdgeS003G014082F00AtanPositive.hi = N3.frac (335215517880609190283073007299817193399595391509812339568074474486395536942768181445679246558383934580602720831854079637035773256568654244807368341077687279824965439857307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082F00AtanPositive_exact : atanP q11EdgeS003G014082F00AtanMagnitude = q11EdgeS003G014082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082F00AtanMagnitude q11EdgeS003G014082F00AtanReduced q11EdgeS003G014082F00AtanShifted q11EdgeS003G014082F00AtanPositive
    q11EdgeS003G014082F00AtanReduced_exact q11EdgeS003G014082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F00AtanMagnitude = N3.frac (582265198338612375789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (582265198338612375789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 527914839848612375788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082F00AtanShifted.lo = N3.frac (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ae89e708efdabf0
  have hBridge24 : q11EdgeS003G014082F00AtanShifted.hi = N3.frac (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ef0a44aab40cbf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1106944834815234641250606108462378743762277153005903494734983407581951871119933470731270836123843016037008916365179361551076483122178154370218136297869103861773 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (335215517880401449866919115667071645963848945080592951836340402619531026585072212338595309672052840579463988791580077483953345104673421434143002841935059600975241194403057639 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082F00AtanShifted.hi) = N3.frac (335215517880401449866919115667071645963848945080592951836340402619531026585072212338595309672052840579463988791580077483953345104673421434143002841935059600975241194403057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1106944834804343060579623264558370393019044578129688627970040583775977213587242585324983293723949550421618234859291607550039303329522075319204819637467651239923 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (335215517880609190283073007299817193399595391509812339568074474486395536942768181445679246558383934580602720831854079637035773256568654244807368341077687279824965439857307673 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082F00AtanShifted.lo) = N3.frac (335215517880609190283073007299817193399595391509812339568074474486395536942768181445679246558383934580602720831854079637035773256568654244807368341077687279824965439857307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082F00AtanPositive.lo = N3.frac (335215517880401449866919115667071645963848945080592951836340402619531026585072212338595309672052840579463988791580077483953345104673421434143002841935059600975241194403057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4321dfeba1d8b88
  have hBridge46 : q11EdgeS003G014082F00AtanPositive.hi = N3.frac (335215517880609190283073007299817193399595391509812339568074474486395536942768181445679246558383934580602720831854079637035773256568654244807368341077687279824965439857307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56cfbe672c1f2d00
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (335215517880401449866919115667071645963848945080592951836340402619531026585072212338595309672052840579463988791580077483953345104673421434143002841935059600975241194403057639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (335215517880401449866919115667071645963848945080592951836340402619531026585072212338595309672052840579463988791580077483953345104673421434143002841935059600975241194403057639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082F00AtanShifted.hi) = q11EdgeS003G014082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (335215517880609190283073007299817193399595391509812339568074474486395536942768181445679246558383934580602720831854079637035773256568654244807368341077687279824965439857307673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (335215517880609190283073007299817193399595391509812339568074474486395536942768181445679246558383934580602720831854079637035773256568654244807368341077687279824965439857307673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082F00AtanShifted.lo) = q11EdgeS003G014082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082F00AtanValue_exact : atanI q11EdgeS003G014082F00AtanArgument = q11EdgeS003G014082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082F00AtanArgument q11EdgeS003G014082F00AtanMagnitude q11EdgeS003G014082F00AtanPositive q11EdgeS003G014082F00AtanValue
    q11EdgeS003G014082F00AtanMagnitude_exact q11EdgeS003G014082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F00AtanArgument = N3.frac (582265198338612375789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (582265198338612375789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 582265198338612375789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082F00AtanPositive.lo = N3.frac (335215517880401449866919115667071645963848945080592951836340402619531026585072212338595309672052840579463988791580077483953345104673421434143002841935059600975241194403057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4321dfeba1d8b88
  have hBridge10 : q11EdgeS003G014082F00AtanPositive.hi = N3.frac (335215517880609190283073007299817193399595391509812339568074474486395536942768181445679246558383934580602720831854079637035773256568654244807368341077687279824965439857307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56cfbe672c1f2d00
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1624773678538 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (335215517880401449866919115667071645963848945080592951836340402619531026585072212338595309672052840579463988791580077483953345104673421434143002841935059600975241194403057639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 132430458218500081501186586774650071841916220411734289690971455672014617942637233002613484982606541015273755078890242549148484680113610311698824952612924332316365288441380864 rfl
  have hInt13 : (335215517880401449866919115667071645963848945080592951836340402619531026585072212338595309672052840579463988791580077483953345104673421434143002841935059600975241194403057639 : Int) * 1099511627776 < ((1624773678538 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 94415510908702550090727459215502549406697073379050100220220636137047454148206713650797132415578617075282692131149670371790271198516247426896842009330832467683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS003G014082F00AtanPositive.lo) = N3.frac (1624773678538) 1099511627776 := root129_rdn_cert (1624773678538 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1624773678540 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (335215517880609190283073007299817193399595391509812339568074474486395536942768181445679246558383934580602720831854079637035773256568654244807368341077687279824965439857307673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 133997492211526484346435785878295533591894700557963669276544304498459547695461984901553117259337446127071004258639642821104535869543874533628449552642039940452188709084725247 rfl
  have hInt17 : (335215517880609190283073007299817193399595391509812339568074474486395536942768181445679246558383934580602720831854079637035773256568654244807368341077687279824965439857307673 : Int) * 1099511627776 ≤ (1624773678540 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 92848476915676147245478260111857087656718593232820720634647787310602524395381961751857500138847711963485442951400270099834220009085983204967217409301716859547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS003G014082F00AtanPositive.hi) = N3.frac (1624773678540) 1099511627776 := root129_rup_cert (1624773678540 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082F00AtanValue.lo = N3.frac (812386839269) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G014082F00AtanValue.hi = N3.frac (406193419635) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1624773678538 : Int) * 549755813888 = (812386839269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082F00AtanPositive.lo) = q11EdgeS003G014082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1624773678540 : Int) * 274877906944 = (406193419635 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082F00AtanPositive.hi) = q11EdgeS003G014082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082F00 : EV := ⟨⟨((155380678093 : Rat) / 274877906944), ((621522712377 : Rat) / 1099511627776)⟩, ⟨((145542650393 : Rat) / 137438953472), ((1164341203145 : Rat) / 1099511627776)⟩, ⟨((812386839269 : Rat) / 549755813888), ((406193419635 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G014082F00AtU_exact : edge q11EdgeS003G014082F00U q11EdgeS003G014082Y = q11EdgeS003G014082F00 := by
  refine q11Edge082_exact q11EdgeS003G014082F00U q11EdgeS003G014082Y q11EdgeS003G014082F00LogArgument q11EdgeS003G014082F00AtanArgument q11EdgeS003G014082F00LogValue q11EdgeS003G014082F00AtanValue q11EdgeS003G014082F00
    q11EdgeS003G014082F00LogArgument_exact q11EdgeS003G014082F00AtanArgument_exact q11EdgeS003G014082F00LogValue_exact q11EdgeS003G014082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082F00U = N3.frac (582265198338612375789) (202816461802779805000) := rfl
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
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (582265198338612375789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 582265198338612375789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082F00LogValue.lo = N3.frac (145542650393) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G014082F00LogValue.hi = N3.frac (1164341203145) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (145542650393 : Int) * (137438953472 : Int) = (145542650393 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.lo) = N3.frac (145542650393) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1164341203145 : Int) * (1099511627776 : Int) = (1164341203145 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.hi) = N3.frac (1164341203145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082F00AtanValue.lo = N3.frac (812386839269) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G014082F00AtanValue.hi = N3.frac (406193419635) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((145542650393 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (8103696921 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.lo) - (1 : Rat)) = N3.frac (8103696921) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27874882257067918859656232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (582265198338612375789 : Int) * (8103696921 : Int) * (27874882257067918859656232960000 : Int) = (4718500694982067425093814245669 : Int) * 202816461802779805000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.lo) - (1 : Rat))) = N3.frac (4718500694982067425093814245669) (27874882257067918859656232960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (812386839269 : Int) * (174218014106674492872851456 : Int) = (68989868666918999287203125 : Int) * 40563292360555961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082F00AtanValue.lo) = N3.frac (68989868666918999287203125) (174218014106674492872851456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27874882257067918859656232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27874882257067918859656232960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4718500694982067425093814245669 : Int) * 174218014106674492872851456 + (68989868666918999287203125 : Int) * 27874882257067918859656232960000) * (27874882257067918859656232960000 : Int) = (15756879681689107311046314245669 : Int) * 27874882257067918859656232960000 * 174218014106674492872851456 := rfl
  have hBridge57 : ((q11EdgeS003G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F00AtanValue.lo)) = N3.frac (15756879681689107311046314245669) (27874882257067918859656232960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1164341203145 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (64829575369 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.hi) - (1 : Rat)) = N3.frac (64829575369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (222999058056543350877249863680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (582265198338612375789 : Int) * (64829575369 : Int) * (222999058056543350877249863680000 : Int) = (37748005560438804599089126341141 : Int) * 202816461802779805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.hi) - (1 : Rat))) = N3.frac (37748005560438804599089126341141) (222999058056543350877249863680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (87109007053337246436425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (406193419635 : Int) * (87109007053337246436425728 : Int) = (34494934333501960861171875 : Int) * 40563292360555961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082F00AtanValue.hi) = N3.frac (34494934333501960861171875) (87109007053337246436425728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (222999058056543350877249863680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (87109007053337246436425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (222999058056543350877249863680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((37748005560438804599089126341141 : Int) * 87109007053337246436425728 + (34494934333501960861171875 : Int) * 222999058056543350877249863680000) * (222999058056543350877249863680000 : Int) = (126055037454203824403689126341141 : Int) * 222999058056543350877249863680000 * 87109007053337246436425728 := rfl
  have hBridge77 : ((q11EdgeS003G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F00AtanValue.hi)) = N3.frac (126055037454203824403689126341141) (222999058056543350877249863680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27874882257067918859656232960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (621522712372 : Int) * 27874882257067918859656232960000 ≤ (15756879681689107311046314245669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21580823258120209185633566982144 rfl
  have hInt80 : (15756879681689107311046314245669 : Int) * 1099511627776 < ((621522712372 : Int)+1) * 27874882257067918859656232960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6294058998947709674022665977855 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F00AtanValue.lo))) = N3.frac (621522712372) 1099511627776 := root129_rdn_cert (621522712372 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (222999058056543350877249863680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((621522712377 : Int)-1) * 222999058056543350877249863680000 < (126055037454203824403689126341141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40375412128489536949411083452415 rfl
  have hInt84 : (126055037454203824403689126341141 : Int) * 1099511627776 ≤ (621522712377 : Int) * 222999058056543350877249863680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182623645928053813927838780227584 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F00AtanValue.hi))) = N3.frac (621522712377) 1099511627776 := root129_rup_cert (621522712377 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082F00.g.lo = N3.frac (155380678093) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (621522712372 : Int) * 274877906944 = (155380678093 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F00AtanValue.lo))) = q11EdgeS003G014082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082F00.g.hi = N3.frac (621522712377) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (621522712377 : Int) * 1099511627776 = (621522712377 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082F00AtanValue.hi))) = q11EdgeS003G014082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082F00.l.lo = N3.frac (145542650393) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (145542650393 : Int) * 137438953472 = (145542650393 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.lo) = q11EdgeS003G014082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082F00.l.hi = N3.frac (1164341203145) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1164341203145 : Int) * 1099511627776 = (1164341203145 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082F00LogValue.hi) = q11EdgeS003G014082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082F00.a.lo = N3.frac (812386839269) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (812386839269 : Int) * 549755813888 = (812386839269 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G014082F00AtanValue.lo = q11EdgeS003G014082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082F00.a.hi = N3.frac (406193419635) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (406193419635 : Int) * 274877906944 = (406193419635 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G014082F00AtanValue.hi = q11EdgeS003G014082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082F00_exact : edge (q11EdgeS003G014082X + frequencyEdge 0) q11EdgeS003G014082Y = q11EdgeS003G014082F00 := by
  rw [q11EdgeS003G014082F00U_exact]
  exact q11EdgeS003G014082F00AtU_exact

end Li2Lean.P0.Q11Data
end
