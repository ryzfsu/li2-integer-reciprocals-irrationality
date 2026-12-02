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
def q11EdgeS003G014082P02U : Rat := ((379448736535832570789 : Rat) / 202816461802779805000)
def q11EdgeS003G014082P02LogArgument : Rat := ((146935305126631194754249689326348696082521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082P02AtanArgument : Rat := ((379448736535832570789 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082P02U_exact : q11EdgeS003G014082X - pinnedEdge 2 = q11EdgeS003G014082P02U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 32 - (16 : Int) * 202816461802779805000) * (202816461802779805000 : Int) = (379448736535832570789 : Int) * 202816461802779805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G014082X - pinnedEdge 2) = N3.frac (379448736535832570789) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082P02U = N3.frac (379448736535832570789) (202816461802779805000) := rfl
  have hInt9 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (379448736535832570789 : Int) * 202816461802779805000 = (379448736535832570789 : Int) * 202816461802779805000 := rfl
  have hBridge12 : (q11EdgeS003G014082X - pinnedEdge 2) = q11EdgeS003G014082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082P02LogArgument_exact : q11EdgeS003G014082P02U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082P02LogArgument := by
  have hBridge1 : q11EdgeS003G014082P02U = N3.frac (379448736535832570789) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (379448736535832570789 : Int) * (379448736535832570789 : Int) * (41134517178198439669195625315838025000000 : Int) = (143981343658639679674149689326348696082521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082P02U * q11EdgeS003G014082P02U) = N3.frac (143981343658639679674149689326348696082521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02U ^ 2) = (q11EdgeS003G014082P02U * q11EdgeS003G014082P02U) := pow_two q11EdgeS003G014082P02U
  have hBridge8 : (q11EdgeS003G014082P02U ^ 2) = N3.frac (143981343658639679674149689326348696082521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((143981343658639679674149689326348696082521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (146935305126631194754249689326348696082521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082P02U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (146935305126631194754249689326348696082521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082P02LogArgument = N3.frac (146935305126631194754249689326348696082521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146935305126631194754249689326348696082521 : Int) * 41134517178198439669195625315838025000000 = (146935305126631194754249689326348696082521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082P02U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082P02AtanArgument_exact : q11EdgeS003G014082P02U / q11EdgeS003G014082Y = q11EdgeS003G014082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G014082P02U = N3.frac (379448736535832570789) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (379448736535832570789 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (379448736535832570789 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082P02U / q11EdgeS003G014082Y) = N3.frac (379448736535832570789) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082P02AtanArgument = N3.frac (379448736535832570789) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (379448736535832570789 : Int) * 54350358490000000000 = (379448736535832570789 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082P02U / q11EdgeS003G014082Y) = q11EdgeS003G014082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082P02LogK : Int := 2
def q11EdgeS003G014082P02LogDown : Rat := ((490941329813 : Rat) / 549755813888)
def q11EdgeS003G014082P02LogUp : Rat := ((981882659627 : Rat) / 1099511627776)
def q11EdgeS003G014082P02LogY : Rat := ((-58814484075 : Rat) / 1040697143701)
theorem q11EdgeS003G014082P02LogK_exact : logRed q11EdgeS003G014082P02LogArgument = q11EdgeS003G014082P02LogK := by
  have hBridge1 : q11EdgeS003G014082P02LogArgument = N3.frac (146935305126631194754249689326348696082521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2174582997976389740733128319786050419881 : Int) * 146935305126631194754249689326348696082521 + (-7767759007517767076577459179551252673675 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082P02LogArgument.num = (146935305126631194754249689326348696082521 : Int) ∧ q11EdgeS003G014082P02LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (2174582997976389740733128319786050419881) (-7767759007517767076577459179551252673675) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 146935305126631194754249689326348696082521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (146935305126631194754249689326348696082521 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 146935305126631194754249689326348696082521 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 41134517178198439669195625315838025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (41134517178198439669195625315838025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 41134517178198439669195625315838025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (164538068712793758676782501263352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146935305126631194754249689326348696082521 : Int) * 1 * (164538068712793758676782501263352100000000 : Int) = (146935305126631194754249689326348696082521 : Int) * 41134517178198439669195625315838025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082P02LogArgument / pow2z (2 : Int)) = N3.frac (146935305126631194754249689326348696082521) (164538068712793758676782501263352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (164538068712793758676782501263352100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164538068712793758676782501263352099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (146935305126631194754249689326348696082521 : Int) * 3 ≤ (4 : Int) * 164538068712793758676782501263352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217346359471281450444380937074362311752437 rfl
  have hBridge42 : (q11EdgeS003G014082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (164538068712793758676782501263352100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164538068712793758676782501263352099999999 rfl
  have hInt45 : (2 : Int) * 164538068712793758676782501263352100000000 ≤ (146935305126631194754249689326348696082521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111729777954306066909184065452341888247563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G014082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 146935305126631194754249689326348696082521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G014082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G014082P02LogDown_exact : rdn (q11EdgeS003G014082P02LogArgument / pow2z q11EdgeS003G014082P02LogK) = q11EdgeS003G014082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P02LogArgument = N3.frac (146935305126631194754249689326348696082521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (164538068712793758676782501263352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146935305126631194754249689326348696082521 : Int) * 1 * (164538068712793758676782501263352100000000 : Int) = (146935305126631194754249689326348696082521 : Int) * 41134517178198439669195625315838025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P02LogArgument / pow2z q11EdgeS003G014082P02LogK) = N3.frac (146935305126631194754249689326348696082521) (164538068712793758676782501263352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (164538068712793758676782501263352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (981882659626 : Int) * 164538068712793758676782501263352100000000 ≤ (146935305126631194754249689326348696082521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102028649092331367959082724175464531703296 rfl
  have hInt18 : (146935305126631194754249689326348696082521 : Int) * 1099511627776 < ((981882659626 : Int)+1) * 164538068712793758676782501263352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62509419620462390717699777087887568296703 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082P02LogArgument / pow2z q11EdgeS003G014082P02LogK)) = N3.frac (981882659626) 1099511627776 := root129_rdn_cert (981882659626 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P02LogDown = N3.frac (490941329813) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (981882659626 : Int) * 549755813888 = (490941329813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082P02LogArgument / pow2z q11EdgeS003G014082P02LogK)) = q11EdgeS003G014082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P02LogUp_exact : rup (q11EdgeS003G014082P02LogArgument / pow2z q11EdgeS003G014082P02LogK) = q11EdgeS003G014082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P02LogArgument = N3.frac (146935305126631194754249689326348696082521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (164538068712793758676782501263352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146935305126631194754249689326348696082521 : Int) * 1 * (164538068712793758676782501263352100000000 : Int) = (146935305126631194754249689326348696082521 : Int) * 41134517178198439669195625315838025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P02LogArgument / pow2z q11EdgeS003G014082P02LogK) = N3.frac (146935305126631194754249689326348696082521) (164538068712793758676782501263352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (164538068712793758676782501263352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((981882659627 : Int)-1) * 164538068712793758676782501263352100000000 < (146935305126631194754249689326348696082521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102028649092331367959082724175464531703295 rfl
  have hInt18 : (146935305126631194754249689326348696082521 : Int) * 1099511627776 ≤ (981882659627 : Int) * 164538068712793758676782501263352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62509419620462390717699777087887568296704 rfl
  have hBridge19 : (rup (q11EdgeS003G014082P02LogArgument / pow2z q11EdgeS003G014082P02LogK)) = N3.frac (981882659627) 1099511627776 := root129_rup_cert (981882659627 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P02LogUp = N3.frac (981882659627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (981882659627 : Int) * 1099511627776 = (981882659627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082P02LogArgument / pow2z q11EdgeS003G014082P02LogK)) = q11EdgeS003G014082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P02LogY_exact : logCoordinate q11EdgeS003G014082P02LogDown = q11EdgeS003G014082P02LogY := by
  have hBridge1 : q11EdgeS003G014082P02LogDown = N3.frac (490941329813) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((490941329813 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-58814484075 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082P02LogDown - (1 : Rat)) = N3.frac (-58814484075) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((490941329813 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1040697143701 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082P02LogDown + (1 : Rat)) = N3.frac (1040697143701) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58814484075 : Int) * 549755813888 * (1040697143701 : Int) = (-58814484075 : Int) * 549755813888 * (1040697143701 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082P02LogDown - (1 : Rat)) / (q11EdgeS003G014082P02LogDown + (1 : Rat))) = N3.frac (-58814484075) (1040697143701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082P02LogDown = ((q11EdgeS003G014082P02LogDown - (1 : Rat)) / (q11EdgeS003G014082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082P02LogDown = N3.frac (-58814484075) (1040697143701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt23 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58814484075 : Int) * 1040697143701 = (-58814484075 : Int) * 1040697143701 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082P02LogDown = q11EdgeS003G014082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082P02LogH0 : Rat := ((114867549212378017664828868784604045227139208482090558777677233058035787188813207710545931682807583021896944226713630043452 : Rat) / 114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077)
def q11EdgeS003G014082P02LogH1 : Rat := ((106149751639899273119908357635782799691719935869916979731124650486406064024380182542157052573667277 : Rat) / 317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831)
def q11EdgeS003G014082P02LogH2 : Rat := ((98045803922809771756850398375466420196556563016122172906949669330230336352 : Rat) / 489110408709380349718886452199766110367718116414385549209150593722961697385)
def q11EdgeS003G014082P02LogH3 : Rat := ((12935119837622204340113844632436147918824745570311 : Rat) / 90320883177467946706444998160231925589637701039677)
def q11EdgeS003G014082P02LogH4 : Rat := ((11944688285814694141202036 : Rat) / 107222003945834564553762699)
def q11EdgeS003G014082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P02LogP1 : Rat := ((3459143537008428605625 : Rat) / 1083050544907419843977401)
def q11EdgeS003G014082P02LogP2 : Rat := ((11965674009627181882347352232642781781640625 : Rat) / 1172998482824259048135649326756258773891398714801)
def q11EdgeS003G014082P02LogP3 : Rat := ((41390983916351595935109797833975250010895422484531008693603515625 : Rat) / 1270416645998390518750354421298093793162904198478923504439352191488212201)
def q11EdgeS003G014082P02LogP4 : Rat := ((143177354504667439978432174153748478670164136878602535667809283850059096118316650390625 : Rat) / 1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601)
def q11EdgeS003G014082P02LogP5 : Rat := ((495271020480784996791279733690154057617233892854955852810882722452799359867022658272344253525638580322265625 : Rat) / 1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001)
def q11EdgeS003G014082P02LogP6 : Rat := ((1713213549563676498446244863381748156255309574783720208357346180847694171417429586276910796851818892476823137335836887359619140625 : Rat) / 1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401)
theorem q11EdgeS003G014082P02LogH6_exact : hsum (q11EdgeS003G014082P02LogY ^ 2) 6 0 = q11EdgeS003G014082P02LogH6 := by
  have hBridge1 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt2 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge6 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge8 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082P02LogH5_exact : hsum (q11EdgeS003G014082P02LogY ^ 2) 5 1 = q11EdgeS003G014082P02LogH5 := by
  have hBridge1 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt2 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge6 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge8 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3459143537008428605625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1083050544907419843977401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH6)) = q11EdgeS003G014082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 5 0 q11EdgeS003G014082P02LogH6 q11EdgeS003G014082P02LogH5 q11EdgeS003G014082P02LogH6_exact hBridge32
theorem q11EdgeS003G014082P02LogH4_exact : hsum (q11EdgeS003G014082P02LogY ^ 2) 4 2 = q11EdgeS003G014082P02LogH4 := by
  have hBridge1 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt2 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge6 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge8 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P02LogH4 = N3.frac (11944688285814694141202036) (107222003945834564553762699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11913555993981618283751411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3459143537008428605625 : Int) * (1 : Int) * (11913555993981618283751411 : Int) = (3459143537008428605625 : Int) * 1083050544907419843977401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH5) = N3.frac (3459143537008428605625) (11913555993981618283751411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11913555993981618283751411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107222003945834564553762699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11913555993981618283751411 + (3459143537008428605625 : Int) * 9) * (107222003945834564553762699 : Int) = (11944688285814694141202036 : Int) * 9 * 11913555993981618283751411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH5)) = N3.frac (11944688285814694141202036) (107222003945834564553762699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107222003945834564553762699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107222003945834564553762699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11944688285814694141202036 : Int) * 107222003945834564553762699 = (11944688285814694141202036 : Int) * 107222003945834564553762699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH5)) = q11EdgeS003G014082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 4 1 q11EdgeS003G014082P02LogH5 q11EdgeS003G014082P02LogH4 q11EdgeS003G014082P02LogH5_exact hBridge32
theorem q11EdgeS003G014082P02LogH3_exact : hsum (q11EdgeS003G014082P02LogY ^ 2) 3 3 = q11EdgeS003G014082P02LogH3 := by
  have hBridge1 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt2 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge6 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge8 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P02LogH3 = N3.frac (12935119837622204340113844632436147918824745570311) (90320883177467946706444998160231925589637701039677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P02LogH4 = N3.frac (11944688285814694141202036) (107222003945834564553762699) := rfl
  have hInt19 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107222003945834564553762699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12902983311066849529492142594318846512805385862811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3459143537008428605625 : Int) * (11944688285814694141202036 : Int) * (12902983311066849529492142594318846512805385862811 : Int) = (4590932365050687231671719731043058002765672500 : Int) * 1083050544907419843977401 * 107222003945834564553762699 := rfl
  have hBridge23 : ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH4) = N3.frac (4590932365050687231671719731043058002765672500) (12902983311066849529492142594318846512805385862811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12902983311066849529492142594318846512805385862811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90320883177467946706444998160231925589637701039677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12902983311066849529492142594318846512805385862811 + (4590932365050687231671719731043058002765672500 : Int) * 7) * (90320883177467946706444998160231925589637701039677 : Int) = (12935119837622204340113844632436147918824745570311 : Int) * 7 * 12902983311066849529492142594318846512805385862811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH4)) = N3.frac (12935119837622204340113844632436147918824745570311) (90320883177467946706444998160231925589637701039677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90320883177467946706444998160231925589637701039677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90320883177467946706444998160231925589637701039677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12935119837622204340113844632436147918824745570311 : Int) * 90320883177467946706444998160231925589637701039677 = (12935119837622204340113844632436147918824745570311 : Int) * 90320883177467946706444998160231925589637701039677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH4)) = q11EdgeS003G014082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 3 2 q11EdgeS003G014082P02LogH4 q11EdgeS003G014082P02LogH3 q11EdgeS003G014082P02LogH4_exact hBridge32
theorem q11EdgeS003G014082P02LogH2_exact : hsum (q11EdgeS003G014082P02LogY ^ 2) 2 4 = q11EdgeS003G014082P02LogH2 := by
  have hBridge1 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt2 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge6 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge8 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P02LogH2 = N3.frac (98045803922809771756850398375466420196556563016122172906949669330230336352) (489110408709380349718886452199766110367718116414385549209150593722961697385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P02LogH3 = N3.frac (12935119837622204340113844632436147918824745570311) (90320883177467946706444998160231925589637701039677) := rfl
  have hInt19 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90320883177467946706444998160231925589637701039677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97822081741876069943777290439953222073543623282877109841830118744592339477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3459143537008428605625 : Int) * (12935119837622204340113844632436147918824745570311 : Int) * (97822081741876069943777290439953222073543623282877109841830118744592339477 : Int) = (44744436186740362614621587102639624602587946649012613023910117127599375 : Int) * 1083050544907419843977401 * 90320883177467946706444998160231925589637701039677 := rfl
  have hBridge23 : ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH3) = N3.frac (44744436186740362614621587102639624602587946649012613023910117127599375) (97822081741876069943777290439953222073543623282877109841830118744592339477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97822081741876069943777290439953222073543623282877109841830118744592339477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489110408709380349718886452199766110367718116414385549209150593722961697385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97822081741876069943777290439953222073543623282877109841830118744592339477 + (44744436186740362614621587102639624602587946649012613023910117127599375 : Int) * 5) * (489110408709380349718886452199766110367718116414385549209150593722961697385 : Int) = (98045803922809771756850398375466420196556563016122172906949669330230336352 : Int) * 5 * 97822081741876069943777290439953222073543623282877109841830118744592339477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH3)) = N3.frac (98045803922809771756850398375466420196556563016122172906949669330230336352) (489110408709380349718886452199766110367718116414385549209150593722961697385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489110408709380349718886452199766110367718116414385549209150593722961697385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489110408709380349718886452199766110367718116414385549209150593722961697385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98045803922809771756850398375466420196556563016122172906949669330230336352 : Int) * 489110408709380349718886452199766110367718116414385549209150593722961697385 = (98045803922809771756850398375466420196556563016122172906949669330230336352 : Int) * 489110408709380349718886452199766110367718116414385549209150593722961697385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH3)) = q11EdgeS003G014082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 2 3 q11EdgeS003G014082P02LogH3 q11EdgeS003G014082P02LogH2 q11EdgeS003G014082P02LogH3_exact hBridge32
theorem q11EdgeS003G014082P02LogH1_exact : hsum (q11EdgeS003G014082P02LogY ^ 2) 1 5 = q11EdgeS003G014082P02LogH1 := by
  have hBridge1 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt2 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge6 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge8 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P02LogH1 = N3.frac (106149751639899273119908357635782799691719935869916979731124650486406064024380182542157052573667277) (317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P02LogH2 = N3.frac (98045803922809771756850398375466420196556563016122172906949669330230336352) (489110408709380349718886452199766110367718116414385549209150593722961697385) := rfl
  have hInt19 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (489110408709380349718886452199766110367718116414385549209150593722961697385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105946258934517043284947794256268156858409850358870928000244966603189941549201463166305339308159277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3459143537008428605625 : Int) * (98045803922809771756850398375466420196556563016122172906949669330230336352 : Int) * (105946258934517043284947794256268156858409850358870928000244966603189941549201463166305339308159277 : Int) = (67830901794076611653521126504880944436695170348683910293227961072040825059573125283904421836000 : Int) * 1083050544907419843977401 * 489110408709380349718886452199766110367718116414385549209150593722961697385 := rfl
  have hBridge23 : ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH2) = N3.frac (67830901794076611653521126504880944436695170348683910293227961072040825059573125283904421836000) (105946258934517043284947794256268156858409850358870928000244966603189941549201463166305339308159277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105946258934517043284947794256268156858409850358870928000244966603189941549201463166305339308159277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 105946258934517043284947794256268156858409850358870928000244966603189941549201463166305339308159277 + (67830901794076611653521126504880944436695170348683910293227961072040825059573125283904421836000 : Int) * 3) * (317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831 : Int) = (106149751639899273119908357635782799691719935869916979731124650486406064024380182542157052573667277 : Int) * 3 * 105946258934517043284947794256268156858409850358870928000244966603189941549201463166305339308159277 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH2)) = N3.frac (106149751639899273119908357635782799691719935869916979731124650486406064024380182542157052573667277) (317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106149751639899273119908357635782799691719935869916979731124650486406064024380182542157052573667277 : Int) * 317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831 = (106149751639899273119908357635782799691719935869916979731124650486406064024380182542157052573667277 : Int) * 317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH2)) = q11EdgeS003G014082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 1 4 q11EdgeS003G014082P02LogH2 q11EdgeS003G014082P02LogH1 q11EdgeS003G014082P02LogH2_exact hBridge32
theorem q11EdgeS003G014082P02LogH0_exact : hsum (q11EdgeS003G014082P02LogY ^ 2) 0 6 = q11EdgeS003G014082P02LogH0 := by
  have hBridge1 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt2 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge6 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge8 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P02LogH0 = N3.frac (114867549212378017664828868784604045227139208482090558777677233058035787188813207710545931682807583021896944226713630043452) (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P02LogH1 = N3.frac (106149751639899273119908357635782799691719935869916979731124650486406064024380182542157052573667277) (317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831) := rfl
  have hInt19 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3459143537008428605625 : Int) * (106149751639899273119908357635782799691719935869916979731124650486406064024380182542157052573667277 : Int) * (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 : Int) = (122395742446735805445831076445318180790677359728412557360292551331693403648069600002950933130961243118631527245933544375 : Int) * 1083050544907419843977401 * 317838776803551129854843382768804470575229551076612784000734899809569824647604389498916017924477831 := rfl
  have hBridge23 : ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH1) = N3.frac (122395742446735805445831076445318180790677359728412557360292551331693403648069600002950933130961243118631527245933544375) (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 + (122395742446735805445831076445318180790677359728412557360292551331693403648069600002950933130961243118631527245933544375 : Int) * 1) * (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 : Int) = (114867549212378017664828868784604045227139208482090558777677233058035787188813207710545931682807583021896944226713630043452 : Int) * 1 * 114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH1)) = N3.frac (114867549212378017664828868784604045227139208482090558777677233058035787188813207710545931682807583021896944226713630043452) (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114867549212378017664828868784604045227139208482090558777677233058035787188813207710545931682807583021896944226713630043452 : Int) * 114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 = (114867549212378017664828868784604045227139208482090558777677233058035787188813207710545931682807583021896944226713630043452 : Int) * 114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P02LogY ^ 2) * q11EdgeS003G014082P02LogH1)) = q11EdgeS003G014082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 0 5 q11EdgeS003G014082P02LogH1 q11EdgeS003G014082P02LogH0 q11EdgeS003G014082P02LogH1_exact hBridge32
theorem q11EdgeS003G014082P02LogP0_exact : (q11EdgeS003G014082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P02LogP0 := by
  have hBridge1 : q11EdgeS003G014082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082P02LogP1_exact : (q11EdgeS003G014082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P02LogP1 := by
  have hBridge1 : q11EdgeS003G014082P02LogP1 = N3.frac (3459143537008428605625) (1083050544907419843977401) := rfl
  have hBridge2 : q11EdgeS003G014082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt4 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge8 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge10 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3459143537008428605625 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1 * 1083050544907419843977401 := rfl
  have hBridge15 : (q11EdgeS003G014082P02LogP0 * (q11EdgeS003G014082P02LogY ^ 2)) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3459143537008428605625 : Int) * 1083050544907419843977401 = (3459143537008428605625 : Int) * 1083050544907419843977401 := rfl
  have hBridge19 : (q11EdgeS003G014082P02LogP0 * (q11EdgeS003G014082P02LogY ^ 2)) = q11EdgeS003G014082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 0 q11EdgeS003G014082P02LogP0 q11EdgeS003G014082P02LogP1 q11EdgeS003G014082P02LogP0_exact hBridge19
theorem q11EdgeS003G014082P02LogP2_exact : (q11EdgeS003G014082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P02LogP2 := by
  have hBridge1 : q11EdgeS003G014082P02LogP2 = N3.frac (11965674009627181882347352232642781781640625) (1172998482824259048135649326756258773891398714801) := rfl
  have hBridge2 : q11EdgeS003G014082P02LogP1 = N3.frac (3459143537008428605625) (1083050544907419843977401) := rfl
  have hBridge3 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt4 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge8 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge10 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge9.trans hBridge8
  have hInt11 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1172998482824259048135649326756258773891398714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3459143537008428605625 : Int) * (3459143537008428605625 : Int) * (1172998482824259048135649326756258773891398714801 : Int) = (11965674009627181882347352232642781781640625 : Int) * 1083050544907419843977401 * 1083050544907419843977401 := rfl
  have hBridge15 : (q11EdgeS003G014082P02LogP1 * (q11EdgeS003G014082P02LogY ^ 2)) = N3.frac (11965674009627181882347352232642781781640625) (1172998482824259048135649326756258773891398714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1172998482824259048135649326756258773891398714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1172998482824259048135649326756258773891398714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11965674009627181882347352232642781781640625 : Int) * 1172998482824259048135649326756258773891398714801 = (11965674009627181882347352232642781781640625 : Int) * 1172998482824259048135649326756258773891398714801 := rfl
  have hBridge19 : (q11EdgeS003G014082P02LogP1 * (q11EdgeS003G014082P02LogY ^ 2)) = q11EdgeS003G014082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 1 q11EdgeS003G014082P02LogP1 q11EdgeS003G014082P02LogP2 q11EdgeS003G014082P02LogP1_exact hBridge19
theorem q11EdgeS003G014082P02LogP3_exact : (q11EdgeS003G014082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P02LogP3 := by
  have hBridge1 : q11EdgeS003G014082P02LogP3 = N3.frac (41390983916351595935109797833975250010895422484531008693603515625) (1270416645998390518750354421298093793162904198478923504439352191488212201) := rfl
  have hBridge2 : q11EdgeS003G014082P02LogP2 = N3.frac (11965674009627181882347352232642781781640625) (1172998482824259048135649326756258773891398714801) := rfl
  have hBridge3 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt4 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge8 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge10 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge9.trans hBridge8
  have hInt11 : (1172998482824259048135649326756258773891398714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1270416645998390518750354421298093793162904198478923504439352191488212201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11965674009627181882347352232642781781640625 : Int) * (3459143537008428605625 : Int) * (1270416645998390518750354421298093793162904198478923504439352191488212201 : Int) = (41390983916351595935109797833975250010895422484531008693603515625 : Int) * 1172998482824259048135649326756258773891398714801 * 1083050544907419843977401 := rfl
  have hBridge15 : (q11EdgeS003G014082P02LogP2 * (q11EdgeS003G014082P02LogY ^ 2)) = N3.frac (41390983916351595935109797833975250010895422484531008693603515625) (1270416645998390518750354421298093793162904198478923504439352191488212201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1270416645998390518750354421298093793162904198478923504439352191488212201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1270416645998390518750354421298093793162904198478923504439352191488212201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41390983916351595935109797833975250010895422484531008693603515625 : Int) * 1270416645998390518750354421298093793162904198478923504439352191488212201 = (41390983916351595935109797833975250010895422484531008693603515625 : Int) * 1270416645998390518750354421298093793162904198478923504439352191488212201 := rfl
  have hBridge19 : (q11EdgeS003G014082P02LogP2 * (q11EdgeS003G014082P02LogY ^ 2)) = q11EdgeS003G014082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 2 q11EdgeS003G014082P02LogP2 q11EdgeS003G014082P02LogP3 q11EdgeS003G014082P02LogP2_exact hBridge19
theorem q11EdgeS003G014082P02LogP4_exact : (q11EdgeS003G014082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P02LogP4 := by
  have hBridge1 : q11EdgeS003G014082P02LogP4 = N3.frac (143177354504667439978432174153748478670164136878602535667809283850059096118316650390625) (1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601) := rfl
  have hBridge2 : q11EdgeS003G014082P02LogP3 = N3.frac (41390983916351595935109797833975250010895422484531008693603515625) (1270416645998390518750354421298093793162904198478923504439352191488212201) := rfl
  have hBridge3 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt4 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge8 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge10 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge9.trans hBridge8
  have hInt11 : (1270416645998390518750354421298093793162904198478923504439352191488212201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41390983916351595935109797833975250010895422484531008693603515625 : Int) * (3459143537008428605625 : Int) * (1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601 : Int) = (143177354504667439978432174153748478670164136878602535667809283850059096118316650390625 : Int) * 1270416645998390518750354421298093793162904198478923504439352191488212201 * 1083050544907419843977401 := rfl
  have hBridge15 : (q11EdgeS003G014082P02LogP3 * (q11EdgeS003G014082P02LogY ^ 2)) = N3.frac (143177354504667439978432174153748478670164136878602535667809283850059096118316650390625) (1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143177354504667439978432174153748478670164136878602535667809283850059096118316650390625 : Int) * 1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601 = (143177354504667439978432174153748478670164136878602535667809283850059096118316650390625 : Int) * 1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601 := rfl
  have hBridge19 : (q11EdgeS003G014082P02LogP3 * (q11EdgeS003G014082P02LogY ^ 2)) = q11EdgeS003G014082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 3 q11EdgeS003G014082P02LogP3 q11EdgeS003G014082P02LogP4 q11EdgeS003G014082P02LogP3_exact hBridge19
theorem q11EdgeS003G014082P02LogP5_exact : (q11EdgeS003G014082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P02LogP5 := by
  have hBridge1 : q11EdgeS003G014082P02LogP5 = N3.frac (495271020480784996791279733690154057617233892854955852810882722452799359867022658272344253525638580322265625) (1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001) := rfl
  have hBridge2 : q11EdgeS003G014082P02LogP4 = N3.frac (143177354504667439978432174153748478670164136878602535667809283850059096118316650390625) (1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601) := rfl
  have hBridge3 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt4 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge8 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge10 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge9.trans hBridge8
  have hInt11 : (1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143177354504667439978432174153748478670164136878602535667809283850059096118316650390625 : Int) * (3459143537008428605625 : Int) * (1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001 : Int) = (495271020480784996791279733690154057617233892854955852810882722452799359867022658272344253525638580322265625 : Int) * 1375925440708013549155166159172313725433894160504817246756428137703765474664954067094874536469601 * 1083050544907419843977401 := rfl
  have hBridge15 : (q11EdgeS003G014082P02LogP4 * (q11EdgeS003G014082P02LogY ^ 2)) = N3.frac (495271020480784996791279733690154057617233892854955852810882722452799359867022658272344253525638580322265625) (1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (495271020480784996791279733690154057617233892854955852810882722452799359867022658272344253525638580322265625 : Int) * 1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001 = (495271020480784996791279733690154057617233892854955852810882722452799359867022658272344253525638580322265625 : Int) * 1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001 := rfl
  have hBridge19 : (q11EdgeS003G014082P02LogP4 * (q11EdgeS003G014082P02LogY ^ 2)) = q11EdgeS003G014082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 4 q11EdgeS003G014082P02LogP4 q11EdgeS003G014082P02LogP5 q11EdgeS003G014082P02LogP4_exact hBridge19
theorem q11EdgeS003G014082P02LogP6_exact : (q11EdgeS003G014082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P02LogP6 := by
  have hBridge1 : q11EdgeS003G014082P02LogP6 = N3.frac (1713213549563676498446244863381748156255309574783720208357346180847694171417429586276910796851818892476823137335836887359619140625) (1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401) := rfl
  have hBridge2 : q11EdgeS003G014082P02LogP5 = N3.frac (495271020480784996791279733690154057617233892854955852810882722452799359867022658272344253525638580322265625) (1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001) := rfl
  have hBridge3 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hInt4 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge8 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge10 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge9.trans hBridge8
  have hInt11 : (1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (495271020480784996791279733690154057617233892854955852810882722452799359867022658272344253525638580322265625 : Int) * (3459143537008428605625 : Int) * (1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401 : Int) = (1713213549563676498446244863381748156255309574783720208357346180847694171417429586276910796851818892476823137335836887359619140625 : Int) * 1490196798310795868303675814391671779822708196394313587276843383203949269937209585851207542203592490633484580512567487001 * 1083050544907419843977401 := rfl
  have hBridge15 : (q11EdgeS003G014082P02LogP5 * (q11EdgeS003G014082P02LogY ^ 2)) = N3.frac (1713213549563676498446244863381748156255309574783720208357346180847694171417429586276910796851818892476823137335836887359619140625) (1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1713213549563676498446244863381748156255309574783720208357346180847694171417429586276910796851818892476823137335836887359619140625 : Int) * 1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401 = (1713213549563676498446244863381748156255309574783720208357346180847694171417429586276910796851818892476823137335836887359619140625 : Int) * 1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401 := rfl
  have hBridge19 : (q11EdgeS003G014082P02LogP5 * (q11EdgeS003G014082P02LogY ^ 2)) = q11EdgeS003G014082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02LogY ^ 2) 5 q11EdgeS003G014082P02LogP5 q11EdgeS003G014082P02LogP6 q11EdgeS003G014082P02LogP5_exact hBridge19
def q11EdgeS003G014082P02LogPositive : QI := ⟨((1399837495683 : Rat) / 1099511627776), ((1399837495685 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P02LogPositive_exact : logPos q11EdgeS003G014082P02LogArgument q11EdgeS003G014082P02LogK = q11EdgeS003G014082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082P02LogArgument q11EdgeS003G014082P02LogK q11EdgeS003G014082P02LogDown q11EdgeS003G014082P02LogUp q11EdgeS003G014082P02LogY q11EdgeS003G014082P02LogH0 q11EdgeS003G014082P02LogP6 q11EdgeS003G014082P02LogPositive
    q11EdgeS003G014082P02LogDown_exact q11EdgeS003G014082P02LogUp_exact q11EdgeS003G014082P02LogY_exact q11EdgeS003G014082P02LogH0_exact q11EdgeS003G014082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P02LogDown = N3.frac (490941329813) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G014082P02LogUp = N3.frac (981882659627) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082P02LogY = N3.frac (-58814484075) (1040697143701) := rfl
  have hBridge7 : q11EdgeS003G014082P02LogH0 = N3.frac (114867549212378017664828868784604045227139208482090558777677233058035787188813207710545931682807583021896944226713630043452) (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077) := rfl
  have hBridge8 : q11EdgeS003G014082P02LogP6 = N3.frac (1713213549563676498446244863381748156255309574783720208357346180847694171417429586276910796851818892476823137335836887359619140625) (1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (490941329813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490941329812 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1040697143701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1040697143700 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58814484075 : Int) * 1 < (0 : Int) * 1040697143701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58814484074 rfl
  have hBridge16 : q11EdgeS003G014082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G014082P02LogY) = N3.frac (58814484075) (1040697143701) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58814484075) (1040697143701))
  have hInt18 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58814484075 : Int) * (114867549212378017664828868784604045227139208482090558777677233058035787188813207710545931682807583021896944226713630043452 : Int) * (119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977 : Int) = (-6755875643885685712828146190732359223192158735078020091937549089181909356396543423041570908514524542930598202513211983776049212026900 : Int) * 1040697143701 * 114745153469931281859383037708158727046348531122362146220316940506704093785165138110542980749676621778778312699467696499077 := rfl
  have hBridge22 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogH0) = N3.frac (-6755875643885685712828146190732359223192158735078020091937549089181909356396543423041570908514524542930598202513211983776049212026900) (119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6755875643885685712828146190732359223192158735078020091937549089181909356396543423041570908514524542930598202513211983776049212026900 : Int) * (119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977 : Int) = (-13511751287771371425656292381464718446384317470156040183875098178363818712793086846083141817029049085861196405026423967552098424053800 : Int) * 1 * 119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogH0)) = N3.frac (-13511751287771371425656292381464718446384317470156040183875098178363818712793086846083141817029049085861196405026423967552098424053800) (119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1679641953577173318698093083791327851001938471439242909565406728134736009133472253730420521813850028518716906427473408937098473382574160248935851259196688101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58814484075 : Int) * (1713213549563676498446244863381748156255309574783720208357346180847694171417429586276910796851818892476823137335836887359619140625 : Int) * (1679641953577173318698093083791327851001938471439242909565406728134736009133472253730420521813850028518716906427473408937098473382574160248935851259196688101 : Int) = (100761771027887074616318430760916377581738516620312133763688818862728778845300732579517208601636862386362251717430116538409888744354248046875 : Int) * 1040697143701 * 1613958454429799892458053340863483526500501327274606997884212720105356234594388170891475594277600161462266254383697068162439289602915935205264401 := rfl
  have hBridge32 : ((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) = N3.frac (100761771027887074616318430760916377581738516620312133763688818862728778845300732579517208601636862386362251717430116538409888744354248046875) (1679641953577173318698093083791327851001938471439242909565406728134736009133472253730420521813850028518716906427473408937098473382574160248935851259196688101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1040697143701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58814484075 : Int) * (-58814484075 : Int) * (1083050544907419843977401 : Int) = (3459143537008428605625 : Int) * 1040697143701 * 1040697143701 := rfl
  have hBridge37 : (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) = N3.frac (3459143537008428605625) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G014082P02LogY ^ 2) = (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogY) := pow_two q11EdgeS003G014082P02LogY
  have hBridge39 : (q11EdgeS003G014082P02LogY ^ 2) = N3.frac (3459143537008428605625) (1083050544907419843977401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1083050544907419843977401 - (3459143537008428605625 : Int) * 1) * (1083050544907419843977401 : Int) = (1079591401370411415371776 : Int) * 1 * 1083050544907419843977401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2)) = N3.frac (1079591401370411415371776) (1083050544907419843977401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1679641953577173318698093083791327851001938471439242909565406728134736009133472253730420521813850028518716906427473408937098473382574160248935851259196688101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1083050544907419843977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1674277363128902647474323467804856489489851467494102410782030089061555964642745714831907636550541804403344497764215546102614709840783895475397702268512894976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1079591401370411415371776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (100761771027887074616318430760916377581738516620312133763688818862728778845300732579517208601636862386362251717430116538409888744354248046875 : Int) * 1083050544907419843977401 * (1674277363128902647474323467804856489489851467494102410782030089061555964642745714831907636550541804403344497764215546102614709840783895475397702268512894976 : Int) = (100761771027887074616318430760916377581738516620312133763688818862728778845300732579517208601636862386362251717430116538409888744354248046875 : Int) * 1679641953577173318698093083791327851001938471439242909565406728134736009133472253730420521813850028518716906427473408937098473382574160248935851259196688101 * (1079591401370411415371776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) / ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2))) = N3.frac (100761771027887074616318430760916377581738516620312133763688818862728778845300732579517208601636862386362251717430116538409888744354248046875) (1674277363128902647474323467804856489489851467494102410782030089061555964642745714831907636550541804403344497764215546102614709840783895475397702268512894976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1674277363128902647474323467804856489489851467494102410782030089061555964642745714831907636550541804403344497764215546102614709840783895475397702268512894976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (837138681564451323737161733902428244744925733747051205391015044530777982321372857415953818275270902201672248882107773051307354920391947737698851134256447488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (100761771027887074616318430760916377581738516620312133763688818862728778845300732579517208601636862386362251717430116538409888744354248046875 : Int) * (837138681564451323737161733902428244744925733747051205391015044530777982321372857415953818275270902201672248882107773051307354920391947737698851134256447488 : Int) = (100761771027887074616318430760916377581738516620312133763688818862728778845300732579517208601636862386362251717430116538409888744354248046875 : Int) * 1 * 1674277363128902647474323467804856489489851467494102410782030089061555964642745714831907636550541804403344497764215546102614709840783895475397702268512894976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) / ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2)))) = N3.frac (100761771027887074616318430760916377581738516620312133763688818862728778845300732579517208601636862386362251717430116538409888744354248046875) (837138681564451323737161733902428244744925733747051205391015044530777982321372857415953818275270902201672248882107773051307354920391947737698851134256447488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G014082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G014082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G014082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G014082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((981882659627 : Int) * 549755813888 - (490941329813 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G014082P02LogUp - q11EdgeS003G014082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (981882659626 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (490941329813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (981882659626 : Int) = (1 : Int) * 1099511627776 * (490941329813 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G014082P02LogUp - q11EdgeS003G014082P02LogDown) / q11EdgeS003G014082P02LogDown) = N3.frac (1) (981882659626) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (837138681564451323737161733902428244744925733747051205391015044530777982321372857415953818275270902201672248882107773051307354920391947737698851134256447488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13511751287771371425656292381464718446384317470156040183875098178363818712793086846083141817029049085861196405026423967552098424053800 : Int) * 837138681564451323737161733902428244744925733747051205391015044530777982321372857415953818275270902201672248882107773051307354920391947737698851134256447488 - (100761771027887074616318430760916377581738516620312133763688818862728778845300732579517208601636862386362251717430116538409888744354248046875 : Int) * 119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977) * (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 : Int) = (-663053204896980521867417866555046212748081170539542115068466795752350447038382867549002980894718201333345012303706454539099815056275982587743348562828398525 : Int) * 119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977 * 837138681564451323737161733902428244744925733747051205391015044530777982321372857415953818275270902201672248882107773051307354920391947737698851134256447488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) / ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2))))) = N3.frac (-663053204896980521867417866555046212748081170539542115068466795752350447038382867549002980894718201333345012303706454539099815056275982587743348562828398525) (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G014082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-663053204896980521867417866555046212748081170539542115068466795752350447038382867549002980894718201333345012303706454539099815056275982587743348562828398525 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416) * (2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000 : Int) = (3557487121200556610728148457351692649561497567236888967855639603043089114300035754571033865578468430936475706401891381933597942791604430828713073960820141817983171613948447 : Int) * 5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) / ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2))))) + ((q11EdgeS003G014082P02LogK : Rat) * L2.lo)) = N3.frac (3557487121200556610728148457351692649561497567236888967855639603043089114300035754571033865578468430936475706401891381933597942791604430828713073960820141817983171613948447) (2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (837138681564451323737161733902428244744925733747051205391015044530777982321372857415953818275270902201672248882107773051307354920391947737698851134256447488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13511751287771371425656292381464718446384317470156040183875098178363818712793086846083141817029049085861196405026423967552098424053800 : Int) * 837138681564451323737161733902428244744925733747051205391015044530777982321372857415953818275270902201672248882107773051307354920391947737698851134256447488 + (100761771027887074616318430760916377581738516620312133763688818862728778845300732579517208601636862386362251717430116538409888744354248046875 : Int) * 119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977) * (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 : Int) = (-663053204896979111202623476136001584290050517710255970729234111382477755394918789346099146684462088092424589387633045467575771034644444849300927603355742275 : Int) * 119414953469690374019809483668969564461071012580779189299607953040270098043824984758243260060383087964589479923620246569707391282863977 * 837138681564451323737161733902428244744925733747051205391015044530777982321372857415953818275270902201672248882107773051307354920391947737698851134256447488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) / ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2))))) = N3.frac (-663053204896979111202623476136001584290050517710255970729234111382477755394918789346099146684462088092424589387633045467575771034644444849300927603355742275) (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (981882659626 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-663053204896979111202623476136001584290050517710255970729234111382477755394918789346099146684462088092424589387633045467575771034644444849300927603355742275 : Int) * 981882659626 + (1 : Int) * 5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416) * (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 : Int) = (-663053204891011014390339177853399812205583662502928973037096788604421501676466846456150732030971431878644012246810901207647363332065833301962731048516513859 : Int) * 5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 * 981882659626 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) / ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2))))) + ((q11EdgeS003G014082P02LogUp - q11EdgeS003G014082P02LogDown) / q11EdgeS003G014082P02LogDown)) = N3.frac (-663053204891011014390339177853399812205583662502928973037096788604421501676466846456150732030971431878644012246810901207647363332065833301962731048516513859) (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G014082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-663053204891011014390339177853399812205583662502928973037096788604421501676466846456150732030971431878644012246810901207647363332065833301962731048516513859 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416) * (2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000 : Int) = (3557487121203403093714979469239981490367894896715747504317373882399276773676843077891557671490603550116451384613460856135885551514558064188860035403384806627366460910994913 : Int) * 5859970770951159266160132137316997713214480136229358437737105311715445876249610001911676727926896315411705742174754411359151484442743634163891957939795132416 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) / ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2))))) + ((q11EdgeS003G014082P02LogUp - q11EdgeS003G014082P02LogDown) / q11EdgeS003G014082P02LogDown)) + ((q11EdgeS003G014082P02LogK : Rat) * L2.hi)) = N3.frac (3557487121203403093714979469239981490367894896715747504317373882399276773676843077891557671490603550116451384613460856135885551514558064188860035403384806627366460910994913) (2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1399837495683 : Int) * 2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000 ≤ (3557487121200556610728148457351692649561497567236888967855639603043089114300035754571033865578468430936475706401891381933597942791604430828713073960820141817983171613948447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2004165090277685111315938104561341956034451311451932215370138223526343807765099337236965846371303839670778617570956238161460420821734102692131766726580930627614027517263872 rfl
  have hInt115 : (3557487121200556610728148457351692649561497567236888967855639603043089114300035754571033865578468430936475706401891381933597942791604430828713073960820141817983171613948447 : Int) * 1099511627776 < ((1399837495683 : Int)+1) * 2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790086719296041192814679102640137819019755601651819175915331457124103025010784338296174683226405966490961562527937123578247280118752630822602481406027069372385972482736127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) / ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2))))) + ((q11EdgeS003G014082P02LogK : Rat) * L2.lo))) = N3.frac (1399837495683) 1099511627776 := root129_rdn_cert (1399837495683 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1399837495685 : Int)-1) * 2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000 < (3557487121203403093714979469239981490367894896715747504317373882399276773676843077891557671490603550116451384613460856135885551514558064188860035403384806627366460910994913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2339654422991215060314991723657922390499383601822685854984875201992746781055870889114202638004410288001367533341750646311078750269929391471981255298818104316292648285503487 rfl
  have hInt119 : (3557487121203403093714979469239981490367894896715747504317373882399276773676843077891557671490603550116451384613460856135885551514558064188860035403384806627366460910994913 : Int) * 1099511627776 ≤ (1399837495685 : Int) * 2794251809573726304130617207201479775054206913103751391285469680650446832775883675533140529597709806161740180098893361739707700940486733514734248132608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454597386582511243815625483543557384554823311281065536300594478657700051720012786418937891593299518160372646757142715428628950670557342042752992833789895683707351714496512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) / ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2))))) + ((q11EdgeS003G014082P02LogUp - q11EdgeS003G014082P02LogDown) / q11EdgeS003G014082P02LogDown)) + ((q11EdgeS003G014082P02LogK : Rat) * L2.hi))) = N3.frac (1399837495685) 1099511627776 := root129_rup_cert (1399837495685 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G014082P02LogPositive.lo = N3.frac (1399837495683) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G014082P02LogPositive.hi = N3.frac (1399837495685) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1399837495683 : Int) * 1099511627776 = (1399837495683 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) / ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2))))) + ((q11EdgeS003G014082P02LogK : Rat) * L2.lo))) = q11EdgeS003G014082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1399837495685 : Int) * 1099511627776 = (1399837495685 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G014082P02LogY * q11EdgeS003G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P02LogY) * q11EdgeS003G014082P02LogP6) / ((1 : Rat) - (q11EdgeS003G014082P02LogY ^ 2))))) + ((q11EdgeS003G014082P02LogUp - q11EdgeS003G014082P02LogDown) / q11EdgeS003G014082P02LogDown)) + ((q11EdgeS003G014082P02LogK : Rat) * L2.hi))) = q11EdgeS003G014082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G014082P02LogValue : QI := ⟨((1399837495683 : Rat) / 1099511627776), ((1399837495685 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P02LogValue_exact : logI q11EdgeS003G014082P02LogArgument = q11EdgeS003G014082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082P02LogArgument q11EdgeS003G014082P02LogK q11EdgeS003G014082P02LogPositive q11EdgeS003G014082P02LogValue q11EdgeS003G014082P02LogK_exact q11EdgeS003G014082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P02LogArgument = N3.frac (146935305126631194754249689326348696082521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (146935305126631194754249689326348696082521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146935305126631194754249689326348696082520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P02LogPositive.lo = N3.frac (1399837495683) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G014082P02LogPositive.hi = N3.frac (1399837495685) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G014082P02LogValue.lo = N3.frac (1399837495683) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G014082P02LogValue.hi = N3.frac (1399837495685) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1399837495683 : Int) * 1099511627776 = (1399837495683 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G014082P02LogPositive.lo = q11EdgeS003G014082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1399837495685 : Int) * 1099511627776 = (1399837495685 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G014082P02LogPositive.hi = q11EdgeS003G014082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082P02AtanMagnitude : Rat := ((379448736535832570789 : Rat) / 54350358490000000000)
def q11EdgeS003G014082P02AtanReduced : Rat := ((54350358490000000000 : Rat) / 379448736535832570789)
def q11EdgeS003G014082P02AtanRatio : Rat := ((-162047302575832570789 : Rat) / 1572145304633330283156)
def q11EdgeS003G014082P02AtanDown : Rat := ((-14166382467 : Rat) / 137438953472)
def q11EdgeS003G014082P02AtanUp : Rat := ((-113331059735 : Rat) / 1099511627776)
def q11EdgeS003G014082P02AtanIndex : Nat := 1
theorem q11EdgeS003G014082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082P02AtanArgument = q11EdgeS003G014082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082P02AtanArgument = N3.frac (379448736535832570789) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (379448736535832570789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379448736535832570789 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082P02AtanMagnitude = N3.frac (379448736535832570789) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (379448736535832570789 : Int) * 54350358490000000000 = (379448736535832570789 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082P02AtanArgument = q11EdgeS003G014082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082P02AtanMagnitude = q11EdgeS003G014082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G014082P02AtanMagnitude = N3.frac (379448736535832570789) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (379448736535832570789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325098378045832570788 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (379448736535832570789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (379448736535832570789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (379448736535832570789 : Int) = (54350358490000000000 : Int) * 1 * (379448736535832570789 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082P02AtanMagnitude) = N3.frac (54350358490000000000) (379448736535832570789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082P02AtanReduced = N3.frac (54350358490000000000) (379448736535832570789) := rfl
  have hInt14 : (379448736535832570789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (379448736535832570789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 379448736535832570789 = (54350358490000000000 : Int) * 379448736535832570789 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082P02AtanMagnitude) = q11EdgeS003G014082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082P02AtanIndex_exact : atIdx q11EdgeS003G014082P02AtanReduced = q11EdgeS003G014082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G014082P02AtanReduced = N3.frac (54350358490000000000) (379448736535832570789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (379448736535832570789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379448736535832570788 rfl
  have hInt12 : (1 : Int) * 379448736535832570789 ≤ (54350358490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55354131384167429211 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (379448736535832570789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379448736535832570788 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (54350358490000000000 : Int) * 8 < (3 : Int) * 379448736535832570789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703543341687497712366 rfl
  have hBridge25 : q11EdgeS003G014082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G014082P02AtanIndex]
theorem q11EdgeS003G014082P02AtanRatio_exact : (q11EdgeS003G014082P02AtanReduced - (q11EdgeS003G014082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082P02AtanReduced * ((q11EdgeS003G014082P02AtanIndex : Rat) / 4)) = q11EdgeS003G014082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G014082P02AtanReduced = N3.frac (54350358490000000000) (379448736535832570789) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G014082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G014082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (379448736535832570789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1517794946143330283156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 4 - (1 : Int) * 379448736535832570789) * (1517794946143330283156 : Int) = (-162047302575832570789 : Int) * 379448736535832570789 * 4 := rfl
  have hBridge16 : (q11EdgeS003G014082P02AtanReduced - ((q11EdgeS003G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-162047302575832570789) (1517794946143330283156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (379448736535832570789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (379448736535832570789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (1 : Int) * (379448736535832570789 : Int) = (13587589622500000000 : Int) * 379448736535832570789 * 4 := rfl
  have hBridge22 : (q11EdgeS003G014082P02AtanReduced * ((q11EdgeS003G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (13587589622500000000) (379448736535832570789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (379448736535832570789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379448736535832570789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 379448736535832570789 + (13587589622500000000 : Int) * 1) * (379448736535832570789 : Int) = (393036326158332570789 : Int) * 1 * 379448736535832570789 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082P02AtanReduced * ((q11EdgeS003G014082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (393036326158332570789) (379448736535832570789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1517794946143330283156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (379448736535832570789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1572145304633330283156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (393036326158332570789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-162047302575832570789 : Int) * 379448736535832570789 * (1572145304633330283156 : Int) = (-162047302575832570789 : Int) * 1517794946143330283156 * (393036326158332570789 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082P02AtanReduced - ((q11EdgeS003G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P02AtanReduced * ((q11EdgeS003G014082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-162047302575832570789) (1572145304633330283156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082P02AtanRatio = N3.frac (-162047302575832570789) (1572145304633330283156) := rfl
  have hInt35 : (1572145304633330283156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1572145304633330283156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-162047302575832570789 : Int) * 1572145304633330283156 = (-162047302575832570789 : Int) * 1572145304633330283156 := rfl
  have hBridge38 : ((q11EdgeS003G014082P02AtanReduced - ((q11EdgeS003G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P02AtanReduced * ((q11EdgeS003G014082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082P02AtanDown_exact : rdn q11EdgeS003G014082P02AtanRatio = q11EdgeS003G014082P02AtanDown := by
  have hBridge1 : q11EdgeS003G014082P02AtanRatio = N3.frac (-162047302575832570789) (1572145304633330283156) := rfl
  have hInt2 : 0 < (1572145304633330283156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-113331059736 : Int) * 1572145304633330283156 ≤ (-162047302575832570789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1208204310318291971552 rfl
  have hInt4 : (-162047302575832570789 : Int) * 1099511627776 < ((-113331059736 : Int)+1) * 1572145304633330283156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363940994315038311603 rfl
  have hBridge5 : (rdn q11EdgeS003G014082P02AtanRatio) = N3.frac (-113331059736) 1099511627776 := root129_rdn_cert (-113331059736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113331059736 : Int) * 137438953472 = (-14166382467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082P02AtanRatio) = q11EdgeS003G014082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082P02AtanUp_exact : rup q11EdgeS003G014082P02AtanRatio = q11EdgeS003G014082P02AtanUp := by
  have hBridge1 : q11EdgeS003G014082P02AtanRatio = N3.frac (-162047302575832570789) (1572145304633330283156) := rfl
  have hInt2 : 0 < (1572145304633330283156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-113331059735 : Int)-1) * 1572145304633330283156 < (-162047302575832570789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1208204310318291971551 rfl
  have hInt4 : (-162047302575832570789 : Int) * 1099511627776 ≤ (-113331059735 : Int) * 1572145304633330283156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363940994315038311604 rfl
  have hBridge5 : (rup q11EdgeS003G014082P02AtanRatio) = N3.frac (-113331059735) 1099511627776 := root129_rup_cert (-113331059735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P02AtanUp = N3.frac (-113331059735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113331059735 : Int) * 1099511627776 = (-113331059735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082P02AtanRatio) = q11EdgeS003G014082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082P02AtanH0 : Rat := ((922631212419362776944972666652915224205554499715300841156032288045962313997645461474908862627629032385071233889253 : Rat) / (385 * 2 ^ 370))
def q11EdgeS003G014082P02AtanH1 : Rat := ((48706073854643586592413738268295350005754009685852251655358596366702763023455954034537117449 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS003G014082P02AtanH2 : Rat := ((515072833295532621401706446601391801253605116558458020745345883797333 : Rat) / (385 * 2 ^ 222))
def q11EdgeS003G014082P02AtanH3 : Rat := ((3892780177341196787375418168354506775472302135 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G014082P02AtanH4 : Rat := ((205977947716452464347823 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G014082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P02AtanP1 : Rat := ((200686392201325006089 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G014082P02AtanP2 : Rat := ((40275028014784042223290639852735887075921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G014082P02AtanP3 : Rat := ((8082650068094302353278899762040997672154774095900611730282969 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G014082P02AtanP4 : Rat := ((1622077881591639429210993448873747902613264986295550479350976314195891559617998241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G014082P02AtanP5 : Rat := ((325528957926194173801562711087504670653269928125450023732940139982374033546571610627513674383316289449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G014082P02AtanP6 : Rat := ((65329232123264830468293411303085645723960250508681396526894946628936956578772385162903595017309298730499393301332811454961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G014082P02AtanH6_exact : hsum (-q11EdgeS003G014082P02AtanDown ^ 2) 6 0 = q11EdgeS003G014082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge8 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (-200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082P02AtanH5_exact : hsum (-q11EdgeS003G014082P02AtanDown ^ 2) 5 1 = q11EdgeS003G014082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge8 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (-200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-200686392201325006089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH6)) = q11EdgeS003G014082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P02AtanDown ^ 2) 5 0 q11EdgeS003G014082P02AtanH6 q11EdgeS003G014082P02AtanH5 q11EdgeS003G014082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e6983f9db6582b1 : q11EdgeS003G014082P02AtanH4 = N3.frac (205977947716452464347823) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanH4_exact : hsum (-q11EdgeS003G014082P02AtanDown ^ 2) 4 2 = q11EdgeS003G014082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge8 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (-200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P02AtanH4 = N3.frac (205977947716452464347823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5e6983f9db6582b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-200686392201325006089 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-200686392201325006089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH5) = N3.frac (-200686392201325006089) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-200686392201325006089 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205977947716452464347823 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH5)) = N3.frac (205977947716452464347823) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205977947716452464347823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205977947716452464347823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH5)) = q11EdgeS003G014082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P02AtanDown ^ 2) 4 1 q11EdgeS003G014082P02AtanH5 q11EdgeS003G014082P02AtanH4 q11EdgeS003G014082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b44be36969d1402b : q11EdgeS003G014082P02AtanH3 = N3.frac (3892780177341196787375418168354506775472302135) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanH3_exact : hsum (-q11EdgeS003G014082P02AtanDown ^ 2) 3 3 = q11EdgeS003G014082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge8 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (-200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P02AtanH3 = N3.frac (3892780177341196787375418168354506775472302135) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b44be36969d1402b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P02AtanH4 = N3.frac (205977947716452464347823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5e6983f9db6582b1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-200686392201325006089 : Int) * (205977947716452464347823 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-4592996800027555076409749661657835654321583 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH4) = N3.frac (-4592996800027555076409749661657835654321583) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-4592996800027555076409749661657835654321583 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3892780177341196787375418168354506775472302135 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH4)) = N3.frac (3892780177341196787375418168354506775472302135) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3892780177341196787375418168354506775472302135 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3892780177341196787375418168354506775472302135 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH4)) = q11EdgeS003G014082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P02AtanDown ^ 2) 3 2 q11EdgeS003G014082P02AtanH4 q11EdgeS003G014082P02AtanH3 q11EdgeS003G014082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b56c5b84c2e41c00 : q11EdgeS003G014082P02AtanH2 = N3.frac (515072833295532621401706446601391801253605116558458020745345883797333) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanH2_exact : hsum (-q11EdgeS003G014082P02AtanDown ^ 2) 2 4 = q11EdgeS003G014082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge8 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (-200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P02AtanH2 = N3.frac (515072833295532621401706446601391801253605116558458020745345883797333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b56c5b84c2e41c00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P02AtanH3 = N3.frac (3892780177341196787375418168354506775472302135) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b44be36969d1402b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-200686392201325006089 : Int) * (3892780177341196787375418168354506775472302135 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-781228009423438929126718764747217842781982715089599903179722700015 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH3) = N3.frac (-781228009423438929126718764747217842781982715089599903179722700015) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-781228009423438929126718764747217842781982715089599903179722700015 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (515072833295532621401706446601391801253605116558458020745345883797333 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH3)) = N3.frac (515072833295532621401706446601391801253605116558458020745345883797333) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (515072833295532621401706446601391801253605116558458020745345883797333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (515072833295532621401706446601391801253605116558458020745345883797333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH3)) = q11EdgeS003G014082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P02AtanDown ^ 2) 2 3 q11EdgeS003G014082P02AtanH3 q11EdgeS003G014082P02AtanH2 q11EdgeS003G014082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cbc65148edc2d6d7 : q11EdgeS003G014082P02AtanH1 = N3.frac (48706073854643586592413738268295350005754009685852251655358596366702763023455954034537117449) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanH1_exact : hsum (-q11EdgeS003G014082P02AtanDown ^ 2) 1 5 = q11EdgeS003G014082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge8 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (-200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P02AtanH1 = N3.frac (48706073854643586592413738268295350005754009685852251655358596366702763023455954034537117449) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cbc65148edc2d6d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P02AtanH2 = N3.frac (515072833295532621401706446601391801253605116558458020745345883797333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b56c5b84c2e41c00
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-200686392201325006089 : Int) * (515072833295532621401706446601391801253605116558458020745345883797333 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-103368108634994952806912036351770664848982845578113125191177731962345667366445152666960637 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH2) = N3.frac (-103368108634994952806912036351770664848982845578113125191177731962345667366445152666960637) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-103368108634994952806912036351770664848982845578113125191177731962345667366445152666960637 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48706073854643586592413738268295350005754009685852251655358596366702763023455954034537117449 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH2)) = N3.frac (48706073854643586592413738268295350005754009685852251655358596366702763023455954034537117449) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48706073854643586592413738268295350005754009685852251655358596366702763023455954034537117449 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48706073854643586592413738268295350005754009685852251655358596366702763023455954034537117449 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH2)) = q11EdgeS003G014082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P02AtanDown ^ 2) 1 4 q11EdgeS003G014082P02AtanH2 q11EdgeS003G014082P02AtanH1 q11EdgeS003G014082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f477271c2a2f651b : q11EdgeS003G014082P02AtanH0 = N3.frac (922631212419362776944972666652915224205554499715300841156032288045962313997645461474908862627629032385071233889253) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanH0_exact : hsum (-q11EdgeS003G014082P02AtanDown ^ 2) 0 6 = q11EdgeS003G014082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge8 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (-200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P02AtanH0 = N3.frac (922631212419362776944972666652915224205554499715300841156032288045962313997645461474908862627629032385071233889253) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f477271c2a2f651b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P02AtanH1 = N3.frac (48706073854643586592413738268295350005754009685852251655358596366702763023455954034537117449) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cbc65148edc2d6d7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-200686392201325006089 : Int) * (48706073854643586592413738268295350005754009685852251655358596366702763023455954034537117449 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-3258215413393234818176163825313005467034588366315184671610104570895772063537771276219830495582181098238811048987 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH1) = N3.frac (-3258215413393234818176163825313005467034588366315184671610104570895772063537771276219830495582181098238811048987) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-3258215413393234818176163825313005467034588366315184671610104570895772063537771276219830495582181098238811048987 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (922631212419362776944972666652915224205554499715300841156032288045962313997645461474908862627629032385071233889253 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH1)) = N3.frac (922631212419362776944972666652915224205554499715300841156032288045962313997645461474908862627629032385071233889253) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (922631212419362776944972666652915224205554499715300841156032288045962313997645461474908862627629032385071233889253 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (922631212419362776944972666652915224205554499715300841156032288045962313997645461474908862627629032385071233889253 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P02AtanDown ^ 2)) * q11EdgeS003G014082P02AtanH1)) = q11EdgeS003G014082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P02AtanDown ^ 2) 0 5 q11EdgeS003G014082P02AtanH1 q11EdgeS003G014082P02AtanH0 q11EdgeS003G014082P02AtanH1_exact hBridge33
theorem q11EdgeS003G014082P02AtanP0_exact : (q11EdgeS003G014082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G014082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3ee45129a24c719d : q11EdgeS003G014082P02AtanP1 = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanP1_exact : (q11EdgeS003G014082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G014082P02AtanP1 = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3ee45129a24c719d
  have hBridge2 : q11EdgeS003G014082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge10 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (200686392201325006089 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P02AtanP0 * (q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200686392201325006089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (200686392201325006089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P02AtanP0 * (q11EdgeS003G014082P02AtanDown ^ 2)) = q11EdgeS003G014082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02AtanDown ^ 2) 0 q11EdgeS003G014082P02AtanP0 q11EdgeS003G014082P02AtanP1 q11EdgeS003G014082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4dfafecd767743e7 : q11EdgeS003G014082P02AtanP2 = N3.frac (40275028014784042223290639852735887075921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanP2_exact : (q11EdgeS003G014082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G014082P02AtanP2 = N3.frac (40275028014784042223290639852735887075921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4dfafecd767743e7
  have hBridge2 : q11EdgeS003G014082P02AtanP1 = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3ee45129a24c719d
  have hBridge3 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge10 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200686392201325006089 : Int) * (200686392201325006089 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (40275028014784042223290639852735887075921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P02AtanP1 * (q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (40275028014784042223290639852735887075921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40275028014784042223290639852735887075921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (40275028014784042223290639852735887075921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P02AtanP1 * (q11EdgeS003G014082P02AtanDown ^ 2)) = q11EdgeS003G014082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02AtanDown ^ 2) 1 q11EdgeS003G014082P02AtanP1 q11EdgeS003G014082P02AtanP2 q11EdgeS003G014082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f458579200828734 : q11EdgeS003G014082P02AtanP3 = N3.frac (8082650068094302353278899762040997672154774095900611730282969) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanP3_exact : (q11EdgeS003G014082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G014082P02AtanP3 = N3.frac (8082650068094302353278899762040997672154774095900611730282969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f458579200828734
  have hBridge2 : q11EdgeS003G014082P02AtanP2 = N3.frac (40275028014784042223290639852735887075921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4dfafecd767743e7
  have hBridge3 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge10 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40275028014784042223290639852735887075921 : Int) * (200686392201325006089 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (8082650068094302353278899762040997672154774095900611730282969 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P02AtanP2 * (q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (8082650068094302353278899762040997672154774095900611730282969) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8082650068094302353278899762040997672154774095900611730282969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (8082650068094302353278899762040997672154774095900611730282969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P02AtanP2 * (q11EdgeS003G014082P02AtanDown ^ 2)) = q11EdgeS003G014082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02AtanDown ^ 2) 2 q11EdgeS003G014082P02AtanP2 q11EdgeS003G014082P02AtanP3 q11EdgeS003G014082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aa65c022f4c95e5b : q11EdgeS003G014082P02AtanP4 = N3.frac (1622077881591639429210993448873747902613264986295550479350976314195891559617998241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanP4_exact : (q11EdgeS003G014082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G014082P02AtanP4 = N3.frac (1622077881591639429210993448873747902613264986295550479350976314195891559617998241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_aa65c022f4c95e5b
  have hBridge2 : q11EdgeS003G014082P02AtanP3 = N3.frac (8082650068094302353278899762040997672154774095900611730282969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f458579200828734
  have hBridge3 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge10 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8082650068094302353278899762040997672154774095900611730282969 : Int) * (200686392201325006089 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1622077881591639429210993448873747902613264986295550479350976314195891559617998241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P02AtanP3 * (q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (1622077881591639429210993448873747902613264986295550479350976314195891559617998241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1622077881591639429210993448873747902613264986295550479350976314195891559617998241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1622077881591639429210993448873747902613264986295550479350976314195891559617998241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P02AtanP3 * (q11EdgeS003G014082P02AtanDown ^ 2)) = q11EdgeS003G014082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02AtanDown ^ 2) 3 q11EdgeS003G014082P02AtanP3 q11EdgeS003G014082P02AtanP4 q11EdgeS003G014082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c3528005a4cc5b93 : q11EdgeS003G014082P02AtanP5 = N3.frac (325528957926194173801562711087504670653269928125450023732940139982374033546571610627513674383316289449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanP5_exact : (q11EdgeS003G014082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G014082P02AtanP5 = N3.frac (325528957926194173801562711087504670653269928125450023732940139982374033546571610627513674383316289449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c3528005a4cc5b93
  have hBridge2 : q11EdgeS003G014082P02AtanP4 = N3.frac (1622077881591639429210993448873747902613264986295550479350976314195891559617998241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_aa65c022f4c95e5b
  have hBridge3 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge10 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1622077881591639429210993448873747902613264986295550479350976314195891559617998241 : Int) * (200686392201325006089 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (325528957926194173801562711087504670653269928125450023732940139982374033546571610627513674383316289449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P02AtanP4 * (q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (325528957926194173801562711087504670653269928125450023732940139982374033546571610627513674383316289449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325528957926194173801562711087504670653269928125450023732940139982374033546571610627513674383316289449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (325528957926194173801562711087504670653269928125450023732940139982374033546571610627513674383316289449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P02AtanP4 * (q11EdgeS003G014082P02AtanDown ^ 2)) = q11EdgeS003G014082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02AtanDown ^ 2) 4 q11EdgeS003G014082P02AtanP4 q11EdgeS003G014082P02AtanP5 q11EdgeS003G014082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_32d8ec4d4f08f6fa : q11EdgeS003G014082P02AtanP6 = N3.frac (65329232123264830468293411303085645723960250508681396526894946628936956578772385162903595017309298730499393301332811454961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanP6_exact : (q11EdgeS003G014082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G014082P02AtanP6 = N3.frac (65329232123264830468293411303085645723960250508681396526894946628936956578772385162903595017309298730499393301332811454961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_32d8ec4d4f08f6fa
  have hBridge2 : q11EdgeS003G014082P02AtanP5 = N3.frac (325528957926194173801562711087504670653269928125450023732940139982374033546571610627513674383316289449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c3528005a4cc5b93
  have hBridge3 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14166382467 : Int) * (-14166382467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (200686392201325006089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P02AtanDown ^ 2) = (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanDown) := pow_two q11EdgeS003G014082P02AtanDown
  have hBridge10 : (q11EdgeS003G014082P02AtanDown ^ 2) = N3.frac (200686392201325006089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325528957926194173801562711087504670653269928125450023732940139982374033546571610627513674383316289449 : Int) * (200686392201325006089 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (65329232123264830468293411303085645723960250508681396526894946628936956578772385162903595017309298730499393301332811454961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P02AtanP5 * (q11EdgeS003G014082P02AtanDown ^ 2)) = N3.frac (65329232123264830468293411303085645723960250508681396526894946628936956578772385162903595017309298730499393301332811454961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65329232123264830468293411303085645723960250508681396526894946628936956578772385162903595017309298730499393301332811454961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (65329232123264830468293411303085645723960250508681396526894946628936956578772385162903595017309298730499393301332811454961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P02AtanP5 * (q11EdgeS003G014082P02AtanDown ^ 2)) = q11EdgeS003G014082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P02AtanDown ^ 2) 5 q11EdgeS003G014082P02AtanP5 q11EdgeS003G014082P02AtanP6 q11EdgeS003G014082P02AtanP5_exact hBridge19
def q11EdgeS003G014082P02AtanSeries : QI := ⟨((-3209594276216531279681267070073731983044687642179457633217998041078833755318221450234583190893888704298687404093087547485997463046081394839644907987 : Rat) / (5005 * 2 ^ 481)), ((-3209594276187398131131631262868086244268219187750916199759247274772731585667098427912936741612981680153268859585580648987920479139273091039813064237 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G014082P02AtanShifted : QI := ⟨((423972244872531417619099539547851639017299093179632992293629159468761663069083295366906655400204064930756030797903453442473352440256955150094068060308697258531997 : Rat) / (477313995361328125 * 2 ^ 481)), ((423972244875309771177843322848534842070652215029551417176502475386945456336459560382827903978473902487616675395036899922337160029583705370411785824505031284089699 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G014082P02AtanPositive : QI := ⟨((4257171312835020962060302215581257544842636838616550515627967667250584614213762328922947407652298160335188801681179061924287127482651353395239619306911603349658781 : Rat) / (477313995361328125 * 2 ^ 481)), ((4257171312837799315633946541612588351043558562203600819707267120810711557629578078137367368343750949751239559389649004104658035930916931270960204501103319558251363 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G014082P02AtanValue : QI := ⟨((785342091981 : Rat) / 549755813888), ((392671045991 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_90d02bdea46e40b2 : q11EdgeS003G014082P02AtanSeries.lo = N3.frac (-3209594276216531279681267070073731983044687642179457633217998041078833755318221450234583190893888704298687404093087547485997463046081394839644907987) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c232b5bed06c7f58 : q11EdgeS003G014082P02AtanSeries.hi = N3.frac (-3209594276187398131131631262868086244268219187750916199759247274772731585667098427912936741612981680153268859585580648987920479139273091039813064237) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanSeries_exact : atser q11EdgeS003G014082P02AtanRatio = q11EdgeS003G014082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082P02AtanRatio q11EdgeS003G014082P02AtanDown q11EdgeS003G014082P02AtanUp q11EdgeS003G014082P02AtanH0 q11EdgeS003G014082P02AtanP6 q11EdgeS003G014082P02AtanSeries
    q11EdgeS003G014082P02AtanDown_exact q11EdgeS003G014082P02AtanUp_exact q11EdgeS003G014082P02AtanH0_exact q11EdgeS003G014082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P02AtanDown = N3.frac (-14166382467) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G014082P02AtanUp = N3.frac (-113331059735) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082P02AtanH0 = N3.frac (922631212419362776944972666652915224205554499715300841156032288045962313997645461474908862627629032385071233889253) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f477271c2a2f651b
  have hBridge7 : q11EdgeS003G014082P02AtanP6 = N3.frac (65329232123264830468293411303085645723960250508681396526894946628936956578772385162903595017309298730499393301332811454961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_32d8ec4d4f08f6fa
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14166382467 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14166382466 rfl
  have hBridge11 : q11EdgeS003G014082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-14166382467 : Int) * (922631212419362776944972666652915224205554499715300841156032288045962313997645461474908862627629032385071233889253 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-13070346631124613494625692608666093806622941268779794327783167816660214215158993344720272871950955474160048320314769918927151 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanH0) = N3.frac (-13070346631124613494625692608666093806622941268779794327783167816660214215158993344720272871950955474160048320314769918927151) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G014082P02AtanDown) = N3.frac (14166382467) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14166382467) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14166382467 : Int) * (65329232123264830468293411303085645723960250508681396526894946628936956578772385162903595017309298730499393301332811454961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (925478888533592077143759181295652114583284014611111967047679265875073256525861421555528427264479011051811963418138387927376270568787 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G014082P02AtanDown) * q11EdgeS003G014082P02AtanP6) = N3.frac (925478888533592077143759181295652114583284014611111967047679265875073256525861421555528427264479011051811963418138387927376270568787) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (925478888533592077143759181295652114583284014611111967047679265875073256525861421555528427264479011051811963418138387927376270568787 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (925478888533592077143759181295652114583284014611111967047679265875073256525861421555528427264479011051811963418138387927376270568787 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G014082P02AtanDown) * q11EdgeS003G014082P02AtanP6) / (13 : Rat)) = N3.frac (925478888533592077143759181295652114583284014611111967047679265875073256525861421555528427264479011051811963418138387927376270568787) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-13070346631124613494625692608666093806622941268779794327783167816660214215158993344720272871950955474160048320314769918927151 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (925478888533592077143759181295652114583284014611111967047679265875073256525861421555528427264479011051811963418138387927376270568787 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-3209594276216531279681267070073731983044687642179457633217998041078833755318221450234583190893888704298687404093087547485997463046081394839644907987 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanH0) - (((-q11EdgeS003G014082P02AtanDown) * q11EdgeS003G014082P02AtanP6) / (13 : Rat))) = N3.frac (-3209594276216531279681267070073731983044687642179457633217998041078833755318221450234583190893888704298687404093087547485997463046081394839644907987) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-13070346631124613494625692608666093806622941268779794327783167816660214215158993344720272871950955474160048320314769918927151 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (925478888533592077143759181295652114583284014611111967047679265875073256525861421555528427264479011051811963418138387927376270568787 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-3209594276215818660937096204174331288475089990051228504526747484864207042283497643827058277599290947409693755254577652274165496487377315111306941997 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanH0) + (((-q11EdgeS003G014082P02AtanDown) * q11EdgeS003G014082P02AtanP6) / (13 : Rat))) = N3.frac (-3209594276215818660937096204174331288475089990051228504526747484864207042283497643827058277599290947409693755254577652274165496487377315111306941997) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-113331059735 : Int) * 137438953472 - (-14166382467 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G014082P02AtanUp - q11EdgeS003G014082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-3209594276215818660937096204174331288475089990051228504526747484864207042283497643827058277599290947409693755254577652274165496487377315111306941997 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-3209594276187398131131631262868086244268219187750916199759247274772731585667098427912936741612981680153268859585580648987920479139273091039813064237 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanH0) + (((-q11EdgeS003G014082P02AtanDown) * q11EdgeS003G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P02AtanUp - q11EdgeS003G014082P02AtanDown)) = N3.frac (-3209594276187398131131631262868086244268219187750916199759247274772731585667098427912936741612981680153268859585580648987920479139273091039813064237) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G014082P02AtanSeries.lo = N3.frac (-3209594276216531279681267070073731983044687642179457633217998041078833755318221450234583190893888704298687404093087547485997463046081394839644907987) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_90d02bdea46e40b2
  have hBridge53 : q11EdgeS003G014082P02AtanSeries.hi = N3.frac (-3209594276187398131131631262868086244268219187750916199759247274772731585667098427912936741612981680153268859585580648987920479139273091039813064237) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c232b5bed06c7f58
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-3209594276216531279681267070073731983044687642179457633217998041078833755318221450234583190893888704298687404093087547485997463046081394839644907987 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-3209594276216531279681267070073731983044687642179457633217998041078833755318221450234583190893888704298687404093087547485997463046081394839644907987 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanH0) - (((-q11EdgeS003G014082P02AtanDown) * q11EdgeS003G014082P02AtanP6) / (13 : Rat))) = q11EdgeS003G014082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-3209594276187398131131631262868086244268219187750916199759247274772731585667098427912936741612981680153268859585580648987920479139273091039813064237 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-3209594276187398131131631262868086244268219187750916199759247274772731585667098427912936741612981680153268859585580648987920479139273091039813064237 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G014082P02AtanDown * q11EdgeS003G014082P02AtanH0) + (((-q11EdgeS003G014082P02AtanDown) * q11EdgeS003G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P02AtanUp - q11EdgeS003G014082P02AtanDown)) = q11EdgeS003G014082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2fc0267583863254 : q11EdgeS003G014082P02AtanShifted.lo = N3.frac (423972244872531417619099539547851639017299093179632992293629159468761663069083295366906655400204064930756030797903453442473352440256955150094068060308697258531997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5575641044662ff : q11EdgeS003G014082P02AtanShifted.hi = N3.frac (423972244875309771177843322848534842070652215029551417176502475386945456336459560382827903978473902487616675395036899922337160029583705370411785824505031284089699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanShifted_exact : atanS q11EdgeS003G014082P02AtanReduced = q11EdgeS003G014082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082P02AtanReduced q11EdgeS003G014082P02AtanRatio q11EdgeS003G014082P02AtanIndex q11EdgeS003G014082P02AtanSeries q11EdgeS003G014082P02AtanShifted
    q11EdgeS003G014082P02AtanIndex_exact q11EdgeS003G014082P02AtanRatio_exact q11EdgeS003G014082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G014082P02AtanSeries.lo = N3.frac (-3209594276216531279681267070073731983044687642179457633217998041078833755318221450234583190893888704298687404093087547485997463046081394839644907987) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_90d02bdea46e40b2
  have hBridge9 : q11EdgeS003G014082P02AtanSeries.hi = N3.frac (-3209594276187398131131631262868086244268219187750916199759247274772731585667098427912936741612981680153268859585580648987920479139273091039813064237) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c232b5bed06c7f58
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-3209594276216531279681267070073731983044687642179457633217998041078833755318221450234583190893888704298687404093087547485997463046081394839644907987 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (423972244872531417619099539547851639017299093179632992293629159468761663069083295366906655400204064930756030797903453442473352440256955150094068060308697258531997 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G014082P02AtanSeries.lo) = N3.frac (423972244872531417619099539547851639017299093179632992293629159468761663069083295366906655400204064930756030797903453442473352440256955150094068060308697258531997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-3209594276187398131131631262868086244268219187750916199759247274772731585667098427912936741612981680153268859585580648987920479139273091039813064237 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (423972244875309771177843322848534842070652215029551417176502475386945456336459560382827903978473902487616675395036899922337160029583705370411785824505031284089699 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G014082P02AtanSeries.hi) = N3.frac (423972244875309771177843322848534842070652215029551417176502475386945456336459560382827903978473902487616675395036899922337160029583705370411785824505031284089699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G014082P02AtanShifted.lo = N3.frac (423972244872531417619099539547851639017299093179632992293629159468761663069083295366906655400204064930756030797903453442473352440256955150094068060308697258531997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2fc0267583863254
  have hBridge21 : q11EdgeS003G014082P02AtanShifted.hi = N3.frac (423972244875309771177843322848534842070652215029551417176502475386945456336459560382827903978473902487616675395036899922337160029583705370411785824505031284089699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5575641044662ff
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (423972244872531417619099539547851639017299093179632992293629159468761663069083295366906655400204064930756030797903453442473352440256955150094068060308697258531997 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (423972244872531417619099539547851639017299093179632992293629159468761663069083295366906655400204064930756030797903453442473352440256955150094068060308697258531997 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G014082P02AtanSeries.lo) = q11EdgeS003G014082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (423972244875309771177843322848534842070652215029551417176502475386945456336459560382827903978473902487616675395036899922337160029583705370411785824505031284089699 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (423972244875309771177843322848534842070652215029551417176502475386945456336459560382827903978473902487616675395036899922337160029583705370411785824505031284089699 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G014082P02AtanSeries.hi) = q11EdgeS003G014082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G014082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eeea4c6a153b64e0 : q11EdgeS003G014082P02AtanPositive.lo = N3.frac (4257171312835020962060302215581257544842636838616550515627967667250584614213762328922947407652298160335188801681179061924287127482651353395239619306911603349658781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2865ffca6a31220 : q11EdgeS003G014082P02AtanPositive.hi = N3.frac (4257171312837799315633946541612588351043558562203600819707267120810711557629578078137367368343750949751239559389649004104658035930916931270960204501103319558251363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P02AtanPositive_exact : atanP q11EdgeS003G014082P02AtanMagnitude = q11EdgeS003G014082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082P02AtanMagnitude q11EdgeS003G014082P02AtanReduced q11EdgeS003G014082P02AtanShifted q11EdgeS003G014082P02AtanPositive
    q11EdgeS003G014082P02AtanReduced_exact q11EdgeS003G014082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P02AtanMagnitude = N3.frac (379448736535832570789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (379448736535832570789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325098378045832570788 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082P02AtanShifted.lo = N3.frac (423972244872531417619099539547851639017299093179632992293629159468761663069083295366906655400204064930756030797903453442473352440256955150094068060308697258531997) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2fc0267583863254
  have hBridge24 : q11EdgeS003G014082P02AtanShifted.hi = N3.frac (423972244875309771177843322848534842070652215029551417176502475386945456336459560382827903978473902487616675395036899922337160029583705370411785824505031284089699) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5575641044662ff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (423972244875309771177843322848534842070652215029551417176502475386945456336459560382827903978473902487616675395036899922337160029583705370411785824505031284089699 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4257171312835020962060302215581257544842636838616550515627967667250584614213762328922947407652298160335188801681179061924287127482651353395239619306911603349658781 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P02AtanShifted.hi) = N3.frac (4257171312835020962060302215581257544842636838616550515627967667250584614213762328922947407652298160335188801681179061924287127482651353395239619306911603349658781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (423972244872531417619099539547851639017299093179632992293629159468761663069083295366906655400204064930756030797903453442473352440256955150094068060308697258531997 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4257171312837799315633946541612588351043558562203600819707267120810711557629578078137367368343750949751239559389649004104658035930916931270960204501103319558251363 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P02AtanShifted.lo) = N3.frac (4257171312837799315633946541612588351043558562203600819707267120810711557629578078137367368343750949751239559389649004104658035930916931270960204501103319558251363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082P02AtanPositive.lo = N3.frac (4257171312835020962060302215581257544842636838616550515627967667250584614213762328922947407652298160335188801681179061924287127482651353395239619306911603349658781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eeea4c6a153b64e0
  have hBridge46 : q11EdgeS003G014082P02AtanPositive.hi = N3.frac (4257171312837799315633946541612588351043558562203600819707267120810711557629578078137367368343750949751239559389649004104658035930916931270960204501103319558251363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d2865ffca6a31220
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (4257171312835020962060302215581257544842636838616550515627967667250584614213762328922947407652298160335188801681179061924287127482651353395239619306911603349658781 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4257171312835020962060302215581257544842636838616550515627967667250584614213762328922947407652298160335188801681179061924287127482651353395239619306911603349658781 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P02AtanShifted.hi) = q11EdgeS003G014082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (4257171312837799315633946541612588351043558562203600819707267120810711557629578078137367368343750949751239559389649004104658035930916931270960204501103319558251363 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4257171312837799315633946541612588351043558562203600819707267120810711557629578078137367368343750949751239559389649004104658035930916931270960204501103319558251363 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P02AtanShifted.lo) = q11EdgeS003G014082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082P02AtanValue_exact : atanI q11EdgeS003G014082P02AtanArgument = q11EdgeS003G014082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082P02AtanArgument q11EdgeS003G014082P02AtanMagnitude q11EdgeS003G014082P02AtanPositive q11EdgeS003G014082P02AtanValue
    q11EdgeS003G014082P02AtanMagnitude_exact q11EdgeS003G014082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P02AtanArgument = N3.frac (379448736535832570789) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (379448736535832570789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379448736535832570789 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P02AtanPositive.lo = N3.frac (4257171312835020962060302215581257544842636838616550515627967667250584614213762328922947407652298160335188801681179061924287127482651353395239619306911603349658781) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eeea4c6a153b64e0
  have hBridge10 : q11EdgeS003G014082P02AtanPositive.hi = N3.frac (4257171312837799315633946541612588351043558562203600819707267120810711557629578078137367368343750949751239559389649004104658035930916931270960204501103319558251363) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d2865ffca6a31220
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1570684183962 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (4257171312835020962060302215581257544842636838616550515627967667250584614213762328922947407652298160335188801681179061924287127482651353395239619306911603349658781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 896475808002050944175491124178482406712526352776775437559163461248940022787920567809668789490224667007677918619528479420209654198415437190021926325380391481901056 rfl
  have hInt13 : (4257171312835020962060302215581257544842636838616550515627967667250584614213762328922947407652298160335188801681179061924287127482651353395239619306911603349658781 : Int) * 1099511627776 < ((1570684183962 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2083632738127469685338229223247893432572701175611854592128733378450802399848669804028353832777074473093742253168237051660363831800660999416954073674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS003G014082P02AtanPositive.lo) = N3.frac (1570684183962) 1099511627776 := root129_rdn_cert (1570684183962 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1570684183964 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (4257171312837799315633946541612588351043558562203600819707267120810711557629578078137367368343750949751239559389649004104658035930916931270960204501103319558251363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 971199322167469921836755478261945380184512297014460577513760465868217641795214427496837148320638636384223535939983091727991982282171856400064875450053384300658687 rfl
  have hInt17 : (4257171312837799315633946541612588351043558562203600819707267120810711557629578078137367368343750949751239559389649004104658035930916931270960204501103319558251363 : Int) * 1099511627776 ≤ (1570684183964 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2008909223962050707676964869164430459100715231374169452174136373831524780841375944341185473946660503717196635847782439352581503716904580206911124549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS003G014082P02AtanPositive.hi) = N3.frac (1570684183964) 1099511627776 := root129_rup_cert (1570684183964 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082P02AtanValue.lo = N3.frac (785342091981) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G014082P02AtanValue.hi = N3.frac (392671045991) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1570684183962 : Int) * 549755813888 = (785342091981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082P02AtanPositive.lo) = q11EdgeS003G014082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1570684183964 : Int) * 274877906944 = (392671045991 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082P02AtanPositive.hi) = q11EdgeS003G014082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082P02 : EV := ⟨⟨((-326688299155 : Rat) / 1099511627776), ((-20418018697 : Rat) / 68719476736)⟩, ⟨((1399837495683 : Rat) / 2199023255552), ((1399837495685 : Rat) / 2199023255552)⟩, ⟨((785342091981 : Rat) / 549755813888), ((392671045991 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G014082P02AtU_exact : edge q11EdgeS003G014082P02U q11EdgeS003G014082Y = q11EdgeS003G014082P02 := by
  refine q11Edge082_exact q11EdgeS003G014082P02U q11EdgeS003G014082Y q11EdgeS003G014082P02LogArgument q11EdgeS003G014082P02AtanArgument q11EdgeS003G014082P02LogValue q11EdgeS003G014082P02AtanValue q11EdgeS003G014082P02
    q11EdgeS003G014082P02LogArgument_exact q11EdgeS003G014082P02AtanArgument_exact q11EdgeS003G014082P02LogValue_exact q11EdgeS003G014082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P02U = N3.frac (379448736535832570789) (202816461802779805000) := rfl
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
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (379448736535832570789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379448736535832570789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082P02LogValue.lo = N3.frac (1399837495683) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G014082P02LogValue.hi = N3.frac (1399837495685) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1399837495683 : Int) * (2199023255552 : Int) = (1399837495683 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.lo) = N3.frac (1399837495683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1399837495685 : Int) * (2199023255552 : Int) = (1399837495685 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.hi) = N3.frac (1399837495685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082P02AtanValue.lo = N3.frac (785342091981) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G014082P02AtanValue.hi = N3.frac (392671045991) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1399837495683 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-799185759869 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.lo) - (1 : Rat)) = N3.frac (-799185759869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (379448736535832570789 : Int) * (-799185759869 : Int) * (445998116113086701754499727360000 : Int) = (-303250026839721335832566697866641 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.lo) - (1 : Rat))) = N3.frac (-303250026839721335832566697866641) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (785342091981 : Int) * (174218014106674492872851456 : Int) = (66693162869459225419828125 : Int) * 40563292360555961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082P02AtanValue.lo) = N3.frac (66693162869459225419828125) (174218014106674492872851456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-303250026839721335832566697866641 : Int) * 174218014106674492872851456 + (66693162869459225419828125 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (-132515529893905718757806697866641 : Int) * 445998116113086701754499727360000 * 174218014106674492872851456 := rfl
  have hBridge57 : ((q11EdgeS003G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P02AtanValue.lo)) = N3.frac (-132515529893905718757806697866641) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1399837495685 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-799185759867 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.hi) - (1 : Rat)) = N3.frac (-799185759867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (379448736535832570789 : Int) * (-799185759867 : Int) * (445998116113086701754499727360000 : Int) = (-303250026838962438359495032725063 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.hi) - (1 : Rat))) = N3.frac (-303250026838962438359495032725063) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (87109007053337246436425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (392671045991 : Int) * (87109007053337246436425728 : Int) = (33346581434772073927484375 : Int) * 40563292360555961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082P02AtanValue.hi) = N3.frac (33346581434772073927484375) (87109007053337246436425728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (87109007053337246436425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-303250026838962438359495032725063 : Int) * 87109007053337246436425728 + (33346581434772073927484375 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (-132515529892929419850775032725063 : Int) * 445998116113086701754499727360000 * 87109007053337246436425728 := rfl
  have hBridge77 : ((q11EdgeS003G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P02AtanValue.hi)) = N3.frac (-132515529892929419850775032725063) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-326688299155 : Int) * 445998116113086701754499727360000 ≤ (-132515529893905718757806697866641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71028819554971220243745901379584 rfl
  have hInt80 : (-132515529893905718757806697866641 : Int) * 1099511627776 < ((-326688299155 : Int)+1) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374969296558115481510753825980415 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P02AtanValue.lo))) = N3.frac (-326688299155) 1099511627776 := root129_rdn_cert (-326688299155 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-326688299152 : Int)-1) * 445998116113086701754499727360000 < (-132515529892929419850775032725063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252484587795113648926930723930111 rfl
  have hInt84 : (-132515529892929419850775032725063 : Int) * 1099511627776 ≤ (-326688299152 : Int) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193513528317973052827569003429888 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P02AtanValue.hi))) = N3.frac (-326688299152) 1099511627776 := root129_rup_cert (-326688299152 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082P02.g.lo = N3.frac (-326688299155) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-326688299155 : Int) * 1099511627776 = (-326688299155 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P02AtanValue.lo))) = q11EdgeS003G014082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082P02.g.hi = N3.frac (-20418018697) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-326688299152 : Int) * 68719476736 = (-20418018697 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P02AtanValue.hi))) = q11EdgeS003G014082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082P02.l.lo = N3.frac (1399837495683) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1399837495683 : Int) * 2199023255552 = (1399837495683 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.lo) = q11EdgeS003G014082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082P02.l.hi = N3.frac (1399837495685) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1399837495685 : Int) * 2199023255552 = (1399837495685 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P02LogValue.hi) = q11EdgeS003G014082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082P02.a.lo = N3.frac (785342091981) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (785342091981 : Int) * 549755813888 = (785342091981 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G014082P02AtanValue.lo = q11EdgeS003G014082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082P02.a.hi = N3.frac (392671045991) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (392671045991 : Int) * 274877906944 = (392671045991 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G014082P02AtanValue.hi = q11EdgeS003G014082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082P02_exact : edge (q11EdgeS003G014082X - pinnedEdge 2) q11EdgeS003G014082Y = q11EdgeS003G014082P02 := by
  rw [q11EdgeS003G014082P02U_exact]
  exact q11EdgeS003G014082P02AtU_exact

end Li2Lean.P0.Q11Data
end
