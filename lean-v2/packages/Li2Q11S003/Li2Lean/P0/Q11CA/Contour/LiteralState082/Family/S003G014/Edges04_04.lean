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
def q11EdgeS003G014082P04U : Rat := ((328744621085137619539 : Rat) / 202816461802779805000)
def q11EdgeS003G014082P04LogArgument : Rat := ((111026987360402225023729913698767514572521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082P04AtanArgument : Rat := ((328744621085137619539 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082P04U_exact : q11EdgeS003G014082X - pinnedEdge 4 = q11EdgeS003G014082P04U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 32 - (24 : Int) * 202816461802779805000) * (202816461802779805000 : Int) = (328744621085137619539 : Int) * 202816461802779805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G014082X - pinnedEdge 4) = N3.frac (328744621085137619539) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082P04U = N3.frac (328744621085137619539) (202816461802779805000) := rfl
  have hInt9 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (328744621085137619539 : Int) * 202816461802779805000 = (328744621085137619539 : Int) * 202816461802779805000 := rfl
  have hBridge12 : (q11EdgeS003G014082X - pinnedEdge 4) = q11EdgeS003G014082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082P04LogArgument_exact : q11EdgeS003G014082P04U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082P04LogArgument := by
  have hBridge1 : q11EdgeS003G014082P04U = N3.frac (328744621085137619539) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (328744621085137619539 : Int) * (328744621085137619539 : Int) * (41134517178198439669195625315838025000000 : Int) = (108073025892410709943629913698767514572521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082P04U * q11EdgeS003G014082P04U) = N3.frac (108073025892410709943629913698767514572521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04U ^ 2) = (q11EdgeS003G014082P04U * q11EdgeS003G014082P04U) := pow_two q11EdgeS003G014082P04U
  have hBridge8 : (q11EdgeS003G014082P04U ^ 2) = N3.frac (108073025892410709943629913698767514572521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((108073025892410709943629913698767514572521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (111026987360402225023729913698767514572521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082P04U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (111026987360402225023729913698767514572521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082P04LogArgument = N3.frac (111026987360402225023729913698767514572521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111026987360402225023729913698767514572521 : Int) * 41134517178198439669195625315838025000000 = (111026987360402225023729913698767514572521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082P04U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082P04AtanArgument_exact : q11EdgeS003G014082P04U / q11EdgeS003G014082Y = q11EdgeS003G014082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G014082P04U = N3.frac (328744621085137619539) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (328744621085137619539 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (328744621085137619539 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082P04U / q11EdgeS003G014082Y) = N3.frac (328744621085137619539) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082P04AtanArgument = N3.frac (328744621085137619539) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (328744621085137619539 : Int) * 54350358490000000000 = (328744621085137619539 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082P04U / q11EdgeS003G014082Y) = q11EdgeS003G014082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082P04LogK : Int := 2
def q11EdgeS003G014082P04LogDown : Rat := ((185482096263 : Rat) / 274877906944)
def q11EdgeS003G014082P04LogUp : Rat := ((741928385053 : Rat) / 1099511627776)
def q11EdgeS003G014082P04LogY : Rat := ((-89395810681 : Rat) / 460360003207)
theorem q11EdgeS003G014082P04LogK_exact : logRed q11EdgeS003G014082P04LogArgument = q11EdgeS003G014082P04LogK := by
  have hBridge1 : q11EdgeS003G014082P04LogArgument = N3.frac (111026987360402225023729913698767514572521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (20379627537383608373492303704393038529881 : Int) * 111026987360402225023729913698767514572521 + (-55007055004453404374081645563337460085520 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082P04LogArgument.num = (111026987360402225023729913698767514572521 : Int) ∧ q11EdgeS003G014082P04LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (20379627537383608373492303704393038529881) (-55007055004453404374081645563337460085520) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 111026987360402225023729913698767514572521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (111026987360402225023729913698767514572521 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 111026987360402225023729913698767514572521 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (111026987360402225023729913698767514572521 : Int) * 1 * (164538068712793758676782501263352100000000 : Int) = (111026987360402225023729913698767514572521 : Int) * 41134517178198439669195625315838025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082P04LogArgument / pow2z (2 : Int)) = N3.frac (111026987360402225023729913698767514572521) (164538068712793758676782501263352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (111026987360402225023729913698767514572521 : Int) * 3 ≤ (4 : Int) * 164538068712793758676782501263352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325071312769968359635940263957105856282437 rfl
  have hBridge42 : (q11EdgeS003G014082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (164538068712793758676782501263352100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164538068712793758676782501263352099999999 rfl
  have hInt45 : (2 : Int) * 164538068712793758676782501263352100000000 ≤ (111026987360402225023729913698767514572521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4004824655619157717624738569598343717563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G014082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 111026987360402225023729913698767514572521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G014082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G014082P04LogDown_exact : rdn (q11EdgeS003G014082P04LogArgument / pow2z q11EdgeS003G014082P04LogK) = q11EdgeS003G014082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P04LogArgument = N3.frac (111026987360402225023729913698767514572521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (164538068712793758676782501263352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111026987360402225023729913698767514572521 : Int) * 1 * (164538068712793758676782501263352100000000 : Int) = (111026987360402225023729913698767514572521 : Int) * 41134517178198439669195625315838025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P04LogArgument / pow2z q11EdgeS003G014082P04LogK) = N3.frac (111026987360402225023729913698767514572521) (164538068712793758676782501263352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (164538068712793758676782501263352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (741928385052 : Int) * 164538068712793758676782501263352100000000 ≤ (111026987360402225023729913698767514572521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43146215723264028143897567569556309943296 rfl
  have hInt18 : (111026987360402225023729913698767514572521 : Int) * 1099511627776 < ((741928385052 : Int)+1) * 164538068712793758676782501263352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121391852989529730532884933693795790056703 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082P04LogArgument / pow2z q11EdgeS003G014082P04LogK)) = N3.frac (741928385052) 1099511627776 := root129_rdn_cert (741928385052 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P04LogDown = N3.frac (185482096263) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (741928385052 : Int) * 274877906944 = (185482096263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082P04LogArgument / pow2z q11EdgeS003G014082P04LogK)) = q11EdgeS003G014082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P04LogUp_exact : rup (q11EdgeS003G014082P04LogArgument / pow2z q11EdgeS003G014082P04LogK) = q11EdgeS003G014082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P04LogArgument = N3.frac (111026987360402225023729913698767514572521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (164538068712793758676782501263352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111026987360402225023729913698767514572521 : Int) * 1 * (164538068712793758676782501263352100000000 : Int) = (111026987360402225023729913698767514572521 : Int) * 41134517178198439669195625315838025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P04LogArgument / pow2z q11EdgeS003G014082P04LogK) = N3.frac (111026987360402225023729913698767514572521) (164538068712793758676782501263352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (164538068712793758676782501263352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((741928385053 : Int)-1) * 164538068712793758676782501263352100000000 < (111026987360402225023729913698767514572521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43146215723264028143897567569556309943295 rfl
  have hInt18 : (111026987360402225023729913698767514572521 : Int) * 1099511627776 ≤ (741928385053 : Int) * 164538068712793758676782501263352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121391852989529730532884933693795790056704 rfl
  have hBridge19 : (rup (q11EdgeS003G014082P04LogArgument / pow2z q11EdgeS003G014082P04LogK)) = N3.frac (741928385053) 1099511627776 := root129_rup_cert (741928385053 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P04LogUp = N3.frac (741928385053) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (741928385053 : Int) * 1099511627776 = (741928385053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082P04LogArgument / pow2z q11EdgeS003G014082P04LogK)) = q11EdgeS003G014082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P04LogY_exact : logCoordinate q11EdgeS003G014082P04LogDown = q11EdgeS003G014082P04LogY := by
  have hBridge1 : q11EdgeS003G014082P04LogDown = N3.frac (185482096263) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((185482096263 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-89395810681 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082P04LogDown - (1 : Rat)) = N3.frac (-89395810681) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((185482096263 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (460360003207 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082P04LogDown + (1 : Rat)) = N3.frac (460360003207) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-89395810681 : Int) * 274877906944 * (460360003207 : Int) = (-89395810681 : Int) * 274877906944 * (460360003207 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082P04LogDown - (1 : Rat)) / (q11EdgeS003G014082P04LogDown + (1 : Rat))) = N3.frac (-89395810681) (460360003207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082P04LogDown = ((q11EdgeS003G014082P04LogDown - (1 : Rat)) / (q11EdgeS003G014082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082P04LogDown = N3.frac (-89395810681) (460360003207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt23 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-89395810681 : Int) * 460360003207 = (-89395810681 : Int) * 460360003207 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082P04LogDown = q11EdgeS003G014082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082P04LogH0 : Rat := ((1500476729280372238719279707516806547174652638654929558451878679866528396571852475334458860116623557122134405903702858412 : Rat) / 1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785)
def q11EdgeS003G014082P04LogH1 : Rat := ((2384216293051296927910737927654217113179620638125879420583810863600252334633271951093883749686307 : Rat) / 6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465)
def q11EdgeS003G014082P04LogH2 : Rat := ((6779626859597414659415292834082471923212413693574299138547517678752148832 : Rat) / 32982892967549878876564871741795042813829921696762528449692979422367749785)
def q11EdgeS003G014082P04LogH3 : Rat := ((4581010432968568862470591969686317440428212005775 : Rat) / 31126018574285649132937135017997200159050994291093)
def q11EdgeS003G014082P04LogH4 : Rat := ((2403169156786058296287188 : Rat) / 20981201922722155978200051)
def q11EdgeS003G014082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P04LogP1 : Rat := ((7991610967313193683761 : Rat) / 211931332552749050284849)
def q11EdgeS003G014082P04LogP2 : Rat := ((63865845852880519244977165097321785275105121 : Rat) / 44914889717583909282737568568538528368038952801)
def q11EdgeS003G014082P04LogP3 : Rat := ((510390994154613805667989906931655254265706083066969226652505640081 : Rat) / 9518872429307324351100973085655135011206326608012273722855116716412049)
def q11EdgeS003G014082P04LogP4 : Rat := ((4078846266503895818643637416871790589725082922981371864415123128257597952404797600424641 : Rat) / 2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601)
def q11EdgeS003G014082P04LogP5 : Rat := ((32596552557377007460199092519542918094868860710122521045274864331436340439772311703019794181764453652665954801 : Rat) / 427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249)
def q11EdgeS003G014082P04LogP6 : Rat := ((260498966914135023945921834064768978450801639079882029657119380068361664143572061087392619259431099989095297225481904949515513686561 : Rat) / 90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401)
theorem q11EdgeS003G014082P04LogH6_exact : hsum (q11EdgeS003G014082P04LogY ^ 2) 6 0 = q11EdgeS003G014082P04LogH6 := by
  have hBridge1 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt2 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge6 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge8 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082P04LogH5_exact : hsum (q11EdgeS003G014082P04LogY ^ 2) 5 1 = q11EdgeS003G014082P04LogH5 := by
  have hBridge1 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt2 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge6 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge8 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7991610967313193683761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 211931332552749050284849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH6)) = q11EdgeS003G014082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 5 0 q11EdgeS003G014082P04LogH6 q11EdgeS003G014082P04LogH5 q11EdgeS003G014082P04LogH6_exact hBridge32
theorem q11EdgeS003G014082P04LogH4_exact : hsum (q11EdgeS003G014082P04LogY ^ 2) 4 2 = q11EdgeS003G014082P04LogH4 := by
  have hBridge1 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt2 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge6 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge8 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P04LogH4 = N3.frac (2403169156786058296287188) (20981201922722155978200051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2331244658080239553133339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7991610967313193683761 : Int) * (1 : Int) * (2331244658080239553133339 : Int) = (7991610967313193683761 : Int) * 211931332552749050284849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH5) = N3.frac (7991610967313193683761) (2331244658080239553133339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2331244658080239553133339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20981201922722155978200051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2331244658080239553133339 + (7991610967313193683761 : Int) * 9) * (20981201922722155978200051 : Int) = (2403169156786058296287188 : Int) * 9 * 2331244658080239553133339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH5)) = N3.frac (2403169156786058296287188) (20981201922722155978200051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20981201922722155978200051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20981201922722155978200051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2403169156786058296287188 : Int) * 20981201922722155978200051 = (2403169156786058296287188 : Int) * 20981201922722155978200051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH5)) = q11EdgeS003G014082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 4 1 q11EdgeS003G014082P04LogH5 q11EdgeS003G014082P04LogH4 q11EdgeS003G014082P04LogH5_exact hBridge32
theorem q11EdgeS003G014082P04LogH3_exact : hsum (q11EdgeS003G014082P04LogY ^ 2) 3 3 = q11EdgeS003G014082P04LogH3 := by
  have hBridge1 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt2 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge6 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge8 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P04LogH3 = N3.frac (4581010432968568862470591969686317440428212005775) (31126018574285649132937135017997200159050994291093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P04LogH4 = N3.frac (2403169156786058296287188) (20981201922722155978200051) := rfl
  have hInt19 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20981201922722155978200051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4446574082040807018991019288285314308435856327299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7991610967313193683761 : Int) * (2403169156786058296287188 : Int) * (4446574082040807018991019288285314308435856327299 : Int) = (19205192989680263354224668771571875998907954068 : Int) * 211931332552749050284849 * 20981201922722155978200051 := rfl
  have hBridge23 : ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH4) = N3.frac (19205192989680263354224668771571875998907954068) (4446574082040807018991019288285314308435856327299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4446574082040807018991019288285314308435856327299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31126018574285649132937135017997200159050994291093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4446574082040807018991019288285314308435856327299 + (19205192989680263354224668771571875998907954068 : Int) * 7) * (31126018574285649132937135017997200159050994291093 : Int) = (4581010432968568862470591969686317440428212005775 : Int) * 7 * 4446574082040807018991019288285314308435856327299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH4)) = N3.frac (4581010432968568862470591969686317440428212005775) (31126018574285649132937135017997200159050994291093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31126018574285649132937135017997200159050994291093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31126018574285649132937135017997200159050994291093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4581010432968568862470591969686317440428212005775 : Int) * 31126018574285649132937135017997200159050994291093 = (4581010432968568862470591969686317440428212005775 : Int) * 31126018574285649132937135017997200159050994291093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH4)) = q11EdgeS003G014082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 3 2 q11EdgeS003G014082P04LogH4 q11EdgeS003G014082P04LogH3 q11EdgeS003G014082P04LogH4_exact hBridge32
theorem q11EdgeS003G014082P04LogH2_exact : hsum (q11EdgeS003G014082P04LogY ^ 2) 2 4 = q11EdgeS003G014082P04LogH2 := by
  have hBridge1 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt2 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge6 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge8 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P04LogH2 = N3.frac (6779626859597414659415292834082471923212413693574299138547517678752148832) (32982892967549878876564871741795042813829921696762528449692979422367749785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P04LogH3 = N3.frac (4581010432968568862470591969686317440428212005775) (31126018574285649132937135017997200159050994291093) := rfl
  have hInt19 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31126018574285649132937135017997200159050994291093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6596578593509975775312974348359008562765984339352505689938595884473549957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7991610967313193683761 : Int) * (4581010432968568862470591969686317440428212005775 : Int) * (6596578593509975775312974348359008562765984339352505689938595884473549957 : Int) = (36609653217487776820463697144692672089285870844358689721784358855719775 : Int) * 211931332552749050284849 * 31126018574285649132937135017997200159050994291093 := rfl
  have hBridge23 : ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH3) = N3.frac (36609653217487776820463697144692672089285870844358689721784358855719775) (6596578593509975775312974348359008562765984339352505689938595884473549957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6596578593509975775312974348359008562765984339352505689938595884473549957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32982892967549878876564871741795042813829921696762528449692979422367749785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6596578593509975775312974348359008562765984339352505689938595884473549957 + (36609653217487776820463697144692672089285870844358689721784358855719775 : Int) * 5) * (32982892967549878876564871741795042813829921696762528449692979422367749785 : Int) = (6779626859597414659415292834082471923212413693574299138547517678752148832 : Int) * 5 * 6596578593509975775312974348359008562765984339352505689938595884473549957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH3)) = N3.frac (6779626859597414659415292834082471923212413693574299138547517678752148832) (32982892967549878876564871741795042813829921696762528449692979422367749785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32982892967549878876564871741795042813829921696762528449692979422367749785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32982892967549878876564871741795042813829921696762528449692979422367749785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6779626859597414659415292834082471923212413693574299138547517678752148832 : Int) * 32982892967549878876564871741795042813829921696762528449692979422367749785 = (6779626859597414659415292834082471923212413693574299138547517678752148832 : Int) * 32982892967549878876564871741795042813829921696762528449692979422367749785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH3)) = q11EdgeS003G014082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 2 3 q11EdgeS003G014082P04LogH3 q11EdgeS003G014082P04LogH2 q11EdgeS003G014082P04LogH3_exact hBridge32
theorem q11EdgeS003G014082P04LogH1_exact : hsum (q11EdgeS003G014082P04LogY ^ 2) 1 5 = q11EdgeS003G014082P04LogH1 := by
  have hBridge1 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt2 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge6 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge8 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P04LogH1 = N3.frac (2384216293051296927910737927654217113179620638125879420583810863600252334633271951093883749686307) (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P04LogH2 = N3.frac (6779626859597414659415292834082471923212413693574299138547517678752148832) (32982892967549878876564871741795042813829921696762528449692979422367749785) := rfl
  have hInt19 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32982892967549878876564871741795042813829921696762528449692979422367749785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7991610967313193683761 : Int) * (6779626859597414659415292834082471923212413693574299138547517678752148832 : Int) * (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 : Int) = (54180140365449804507712158254984092749058742298221096594529809734297521457378097834388613517152 : Int) * 211931332552749050284849 * 32982892967549878876564871741795042813829921696762528449692979422367749785 := rfl
  have hBridge23 : ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH2) = N3.frac (54180140365449804507712158254984092749058742298221096594529809734297521457378097834388613517152) (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 + (54180140365449804507712158254984092749058742298221096594529809734297521457378097834388613517152 : Int) * 3) * (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 : Int) = (2384216293051296927910737927654217113179620638125879420583810863600252334633271951093883749686307 : Int) * 3 * 6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH2)) = N3.frac (2384216293051296927910737927654217113179620638125879420583810863600252334633271951093883749686307) (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2384216293051296927910737927654217113179620638125879420583810863600252334633271951093883749686307 : Int) * 6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 = (2384216293051296927910737927654217113179620638125879420583810863600252334633271951093883749686307 : Int) * 6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH2)) = q11EdgeS003G014082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 1 4 q11EdgeS003G014082P04LogH2 q11EdgeS003G014082P04LogH1 q11EdgeS003G014082P04LogH2_exact hBridge32
theorem q11EdgeS003G014082P04LogH0_exact : hsum (q11EdgeS003G014082P04LogY ^ 2) 0 6 = q11EdgeS003G014082P04LogH0 := by
  have hBridge1 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt2 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge6 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge8 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P04LogH0 = N3.frac (1500476729280372238719279707516806547174652638654929558451878679866528396571852475334458860116623557122134405903702858412) (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P04LogH1 = N3.frac (2384216293051296927910737927654217113179620638125879420583810863600252334633271951093883749686307) (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465) := rfl
  have hInt19 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7991610967313193683761 : Int) * (2384216293051296927910737927654217113179620638125879420583810863600252334633271951093883749686307 : Int) * (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 : Int) = (19053729075995551906368593211495280534435219903649528755384334139161861635033263783068303943975783116049419117509960627 : Int) * 211931332552749050284849 * 6990108458057541370209077308197699061291685687482974971967843161597864439527681559778485408507465 := rfl
  have hBridge23 : ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH1) = N3.frac (19053729075995551906368593211495280534435219903649528755384334139161861635033263783068303943975783116049419117509960627) (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 + (19053729075995551906368593211495280534435219903649528755384334139161861635033263783068303943975783116049419117509960627 : Int) * 1) * (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 : Int) = (1500476729280372238719279707516806547174652638654929558451878679866528396571852475334458860116623557122134405903702858412 : Int) * 1 * 1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH1)) = N3.frac (1500476729280372238719279707516806547174652638654929558451878679866528396571852475334458860116623557122134405903702858412) (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1500476729280372238719279707516806547174652638654929558451878679866528396571852475334458860116623557122134405903702858412 : Int) * 1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 = (1500476729280372238719279707516806547174652638654929558451878679866528396571852475334458860116623557122134405903702858412 : Int) * 1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P04LogY ^ 2) * q11EdgeS003G014082P04LogH1)) = q11EdgeS003G014082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 0 5 q11EdgeS003G014082P04LogH1 q11EdgeS003G014082P04LogH0 q11EdgeS003G014082P04LogH1_exact hBridge32
theorem q11EdgeS003G014082P04LogP0_exact : (q11EdgeS003G014082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P04LogP0 := by
  have hBridge1 : q11EdgeS003G014082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082P04LogP1_exact : (q11EdgeS003G014082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P04LogP1 := by
  have hBridge1 : q11EdgeS003G014082P04LogP1 = N3.frac (7991610967313193683761) (211931332552749050284849) := rfl
  have hBridge2 : q11EdgeS003G014082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt4 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge8 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge10 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7991610967313193683761 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 1 * 211931332552749050284849 := rfl
  have hBridge15 : (q11EdgeS003G014082P04LogP0 * (q11EdgeS003G014082P04LogY ^ 2)) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7991610967313193683761 : Int) * 211931332552749050284849 = (7991610967313193683761 : Int) * 211931332552749050284849 := rfl
  have hBridge19 : (q11EdgeS003G014082P04LogP0 * (q11EdgeS003G014082P04LogY ^ 2)) = q11EdgeS003G014082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 0 q11EdgeS003G014082P04LogP0 q11EdgeS003G014082P04LogP1 q11EdgeS003G014082P04LogP0_exact hBridge19
theorem q11EdgeS003G014082P04LogP2_exact : (q11EdgeS003G014082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P04LogP2 := by
  have hBridge1 : q11EdgeS003G014082P04LogP2 = N3.frac (63865845852880519244977165097321785275105121) (44914889717583909282737568568538528368038952801) := rfl
  have hBridge2 : q11EdgeS003G014082P04LogP1 = N3.frac (7991610967313193683761) (211931332552749050284849) := rfl
  have hBridge3 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt4 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge8 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge10 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge9.trans hBridge8
  have hInt11 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44914889717583909282737568568538528368038952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7991610967313193683761 : Int) * (7991610967313193683761 : Int) * (44914889717583909282737568568538528368038952801 : Int) = (63865845852880519244977165097321785275105121 : Int) * 211931332552749050284849 * 211931332552749050284849 := rfl
  have hBridge15 : (q11EdgeS003G014082P04LogP1 * (q11EdgeS003G014082P04LogY ^ 2)) = N3.frac (63865845852880519244977165097321785275105121) (44914889717583909282737568568538528368038952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44914889717583909282737568568538528368038952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44914889717583909282737568568538528368038952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63865845852880519244977165097321785275105121 : Int) * 44914889717583909282737568568538528368038952801 = (63865845852880519244977165097321785275105121 : Int) * 44914889717583909282737568568538528368038952801 := rfl
  have hBridge19 : (q11EdgeS003G014082P04LogP1 * (q11EdgeS003G014082P04LogY ^ 2)) = q11EdgeS003G014082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 1 q11EdgeS003G014082P04LogP1 q11EdgeS003G014082P04LogP2 q11EdgeS003G014082P04LogP1_exact hBridge19
theorem q11EdgeS003G014082P04LogP3_exact : (q11EdgeS003G014082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P04LogP3 := by
  have hBridge1 : q11EdgeS003G014082P04LogP3 = N3.frac (510390994154613805667989906931655254265706083066969226652505640081) (9518872429307324351100973085655135011206326608012273722855116716412049) := rfl
  have hBridge2 : q11EdgeS003G014082P04LogP2 = N3.frac (63865845852880519244977165097321785275105121) (44914889717583909282737568568538528368038952801) := rfl
  have hBridge3 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt4 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge8 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge10 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge9.trans hBridge8
  have hInt11 : (44914889717583909282737568568538528368038952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9518872429307324351100973085655135011206326608012273722855116716412049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63865845852880519244977165097321785275105121 : Int) * (7991610967313193683761 : Int) * (9518872429307324351100973085655135011206326608012273722855116716412049 : Int) = (510390994154613805667989906931655254265706083066969226652505640081 : Int) * 44914889717583909282737568568538528368038952801 * 211931332552749050284849 := rfl
  have hBridge15 : (q11EdgeS003G014082P04LogP2 * (q11EdgeS003G014082P04LogY ^ 2)) = N3.frac (510390994154613805667989906931655254265706083066969226652505640081) (9518872429307324351100973085655135011206326608012273722855116716412049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9518872429307324351100973085655135011206326608012273722855116716412049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9518872429307324351100973085655135011206326608012273722855116716412049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (510390994154613805667989906931655254265706083066969226652505640081 : Int) * 9518872429307324351100973085655135011206326608012273722855116716412049 = (510390994154613805667989906931655254265706083066969226652505640081 : Int) * 9518872429307324351100973085655135011206326608012273722855116716412049 := rfl
  have hBridge19 : (q11EdgeS003G014082P04LogP2 * (q11EdgeS003G014082P04LogY ^ 2)) = q11EdgeS003G014082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 2 q11EdgeS003G014082P04LogP2 q11EdgeS003G014082P04LogP3 q11EdgeS003G014082P04LogP2_exact hBridge19
theorem q11EdgeS003G014082P04LogP4_exact : (q11EdgeS003G014082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P04LogP4 := by
  have hBridge1 : q11EdgeS003G014082P04LogP4 = N3.frac (4078846266503895818643637416871790589725082922981371864415123128257597952404797600424641) (2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601) := rfl
  have hBridge2 : q11EdgeS003G014082P04LogP3 = N3.frac (510390994154613805667989906931655254265706083066969226652505640081) (9518872429307324351100973085655135011206326608012273722855116716412049) := rfl
  have hBridge3 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt4 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge8 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge10 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge9.trans hBridge8
  have hInt11 : (9518872429307324351100973085655135011206326608012273722855116716412049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (510390994154613805667989906931655254265706083066969226652505640081 : Int) * (7991610967313193683761 : Int) * (2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601 : Int) = (4078846266503895818643637416871790589725082922981371864415123128257597952404797600424641 : Int) * 9518872429307324351100973085655135011206326608012273722855116716412049 * 211931332552749050284849 := rfl
  have hBridge15 : (q11EdgeS003G014082P04LogP3 * (q11EdgeS003G014082P04LogY ^ 2)) = N3.frac (4078846266503895818643637416871790589725082922981371864415123128257597952404797600424641) (2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4078846266503895818643637416871790589725082922981371864415123128257597952404797600424641 : Int) * 2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601 = (4078846266503895818643637416871790589725082922981371864415123128257597952404797600424641 : Int) * 2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601 := rfl
  have hBridge19 : (q11EdgeS003G014082P04LogP3 * (q11EdgeS003G014082P04LogY ^ 2)) = q11EdgeS003G014082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 3 q11EdgeS003G014082P04LogP3 q11EdgeS003G014082P04LogP4 q11EdgeS003G014082P04LogP3_exact hBridge19
theorem q11EdgeS003G014082P04LogP5_exact : (q11EdgeS003G014082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P04LogP5 := by
  have hBridge1 : q11EdgeS003G014082P04LogP5 = N3.frac (32596552557377007460199092519542918094868860710122521045274864331436340439772311703019794181764453652665954801) (427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249) := rfl
  have hBridge2 : q11EdgeS003G014082P04LogP4 = N3.frac (4078846266503895818643637416871790589725082922981371864415123128257597952404797600424641) (2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601) := rfl
  have hBridge3 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt4 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge8 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge10 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge9.trans hBridge8
  have hInt11 : (2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4078846266503895818643637416871790589725082922981371864415123128257597952404797600424641 : Int) * (7991610967313193683761 : Int) * (427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249 : Int) = (32596552557377007460199092519542918094868860710122521045274864331436340439772311703019794181764453652665954801 : Int) * 2017347318342724782167121878267734216822997312404898981808901345338489015736704634856705745601 * 211931332552749050284849 := rfl
  have hBridge15 : (q11EdgeS003G014082P04LogP4 * (q11EdgeS003G014082P04LogY ^ 2)) = N3.frac (32596552557377007460199092519542918094868860710122521045274864331436340439772311703019794181764453652665954801) (427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32596552557377007460199092519542918094868860710122521045274864331436340439772311703019794181764453652665954801 : Int) * 427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249 = (32596552557377007460199092519542918094868860710122521045274864331436340439772311703019794181764453652665954801 : Int) * 427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249 := rfl
  have hBridge19 : (q11EdgeS003G014082P04LogP4 * (q11EdgeS003G014082P04LogY ^ 2)) = q11EdgeS003G014082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 4 q11EdgeS003G014082P04LogP4 q11EdgeS003G014082P04LogP5 q11EdgeS003G014082P04LogP4_exact hBridge19
theorem q11EdgeS003G014082P04LogP6_exact : (q11EdgeS003G014082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P04LogP6 := by
  have hBridge1 : q11EdgeS003G014082P04LogP6 = N3.frac (260498966914135023945921834064768978450801639079882029657119380068361664143572061087392619259431099989095297225481904949515513686561) (90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401) := rfl
  have hBridge2 : q11EdgeS003G014082P04LogP5 = N3.frac (32596552557377007460199092519542918094868860710122521045274864331436340439772311703019794181764453652665954801) (427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249) := rfl
  have hBridge3 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hInt4 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge8 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge10 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge9.trans hBridge8
  have hInt11 : (427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32596552557377007460199092519542918094868860710122521045274864331436340439772311703019794181764453652665954801 : Int) * (7991610967313193683761 : Int) * (90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401 : Int) = (260498966914135023945921834064768978450801639079882029657119380068361664143572061087392619259431099989095297225481904949515513686561 : Int) * 427539105398088509902716050304563136115502862554481971052379320556238538221304245757977072488498636076792203978699249 * 211931332552749050284849 := rfl
  have hBridge15 : (q11EdgeS003G014082P04LogP5 * (q11EdgeS003G014082P04LogY ^ 2)) = N3.frac (260498966914135023945921834064768978450801639079882029657119380068361664143572061087392619259431099989095297225481904949515513686561) (90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260498966914135023945921834064768978450801639079882029657119380068361664143572061087392619259431099989095297225481904949515513686561 : Int) * 90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401 = (260498966914135023945921834064768978450801639079882029657119380068361664143572061087392619259431099989095297225481904949515513686561 : Int) * 90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401 := rfl
  have hBridge19 : (q11EdgeS003G014082P04LogP5 * (q11EdgeS003G014082P04LogY ^ 2)) = q11EdgeS003G014082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04LogY ^ 2) 5 q11EdgeS003G014082P04LogP5 q11EdgeS003G014082P04LogP6 q11EdgeS003G014082P04LogP5_exact hBridge19
def q11EdgeS003G014082P04LogPositive : QI := ⟨((1091733349373 : Rat) / 1099511627776), ((1091733351927 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P04LogPositive_exact : logPos q11EdgeS003G014082P04LogArgument q11EdgeS003G014082P04LogK = q11EdgeS003G014082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082P04LogArgument q11EdgeS003G014082P04LogK q11EdgeS003G014082P04LogDown q11EdgeS003G014082P04LogUp q11EdgeS003G014082P04LogY q11EdgeS003G014082P04LogH0 q11EdgeS003G014082P04LogP6 q11EdgeS003G014082P04LogPositive
    q11EdgeS003G014082P04LogDown_exact q11EdgeS003G014082P04LogUp_exact q11EdgeS003G014082P04LogY_exact q11EdgeS003G014082P04LogH0_exact q11EdgeS003G014082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P04LogDown = N3.frac (185482096263) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G014082P04LogUp = N3.frac (741928385053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082P04LogY = N3.frac (-89395810681) (460360003207) := rfl
  have hBridge7 : q11EdgeS003G014082P04LogH0 = N3.frac (1500476729280372238719279707516806547174652638654929558451878679866528396571852475334458860116623557122134405903702858412) (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785) := rfl
  have hBridge8 : q11EdgeS003G014082P04LogP6 = N3.frac (260498966914135023945921834064768978450801639079882029657119380068361664143572061087392619259431099989095297225481904949515513686561) (90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (185482096263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185482096262 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (460360003207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460360003206 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-89395810681 : Int) * 1 < (0 : Int) * 460360003207 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89395810680 rfl
  have hBridge16 : q11EdgeS003G014082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G014082P04LogY) = N3.frac (89395810681) (460360003207) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-89395810681) (460360003207))
  have hInt18 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-89395810681 : Int) * (1500476729280372238719279707516806547174652638654929558451878679866528396571852475334458860116623557122134405903702858412 : Int) * (681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495 : Int) = (-134136333621994246021756866637857490716926542727133185294755069914128378888647813298460506414568741093435116544803829447477700298572 : Int) * 460360003207 * 1481423000204376686812911114305311266640217418751280029696494345727366534936819211551390556172647774006084986786192897785 := rfl
  have hBridge22 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogH0) = N3.frac (-134136333621994246021756866637857490716926542727133185294755069914128378888647813298460506414568741093435116544803829447477700298572) (681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-134136333621994246021756866637857490716926542727133185294755069914128378888647813298460506414568741093435116544803829447477700298572 : Int) * (681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495 : Int) = (-268272667243988492043513733275714981433853085454266370589510139828256757777295626596921012829137482186870233089607658894955400597144 : Int) * 1 * 681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogH0)) = N3.frac (-268272667243988492043513733275714981433853085454266370589510139828256757777295626596921012829137482186870233089607658894955400597144) (681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41712728375916476139752529346514405843018618444235017607478243646054675914046012726307949817110130309071750079947596928050669508135009782436075637532007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89395810681 : Int) * (260498966914135023945921834064768978450801639079882029657119380068361664143572061087392619259431099989095297225481904949515513686561 : Int) * (41712728375916476139752529346514405843018618444235017607478243646054675914046012726307949817110130309071750079947596928050669508135009782436075637532007 : Int) = (23287516328852097383541029860078384289589631999869624959041871444407344165616873976049517587232817038388744355236604943858125724196271529958041 : Int) * 460360003207 * 90608932325427122626005185257007074297934075877053689003751548811850418964379440237082033575436720463650594215440397252440080631591952378401 := rfl
  have hBridge32 : ((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) = N3.frac (23287516328852097383541029860078384289589631999869624959041871444407344165616873976049517587232817038388744355236604943858125724196271529958041) (41712728375916476139752529346514405843018618444235017607478243646054675914046012726307949817110130309071750079947596928050669508135009782436075637532007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (460360003207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-89395810681 : Int) * (-89395810681 : Int) * (211931332552749050284849 : Int) = (7991610967313193683761 : Int) * 460360003207 * 460360003207 := rfl
  have hBridge37 : (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) = N3.frac (7991610967313193683761) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G014082P04LogY ^ 2) = (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogY) := pow_two q11EdgeS003G014082P04LogY
  have hBridge39 : (q11EdgeS003G014082P04LogY ^ 2) = N3.frac (7991610967313193683761) (211931332552749050284849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 211931332552749050284849 - (7991610967313193683761 : Int) * 1) * (211931332552749050284849 : Int) = (203939721585435856601088 : Int) * 1 * 211931332552749050284849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2)) = N3.frac (203939721585435856601088) (211931332552749050284849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (41712728375916476139752529346514405843018618444235017607478243646054675914046012726307949817110130309071750079947596928050669508135009782436075637532007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (211931332552749050284849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (40139804289844587167206390204264259315896663524435360875901753996101429050546991392758141722499150582458987149398876225452702920389461476121170132598784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (203939721585435856601088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23287516328852097383541029860078384289589631999869624959041871444407344165616873976049517587232817038388744355236604943858125724196271529958041 : Int) * 211931332552749050284849 * (40139804289844587167206390204264259315896663524435360875901753996101429050546991392758141722499150582458987149398876225452702920389461476121170132598784 : Int) = (23287516328852097383541029860078384289589631999869624959041871444407344165616873976049517587232817038388744355236604943858125724196271529958041 : Int) * 41712728375916476139752529346514405843018618444235017607478243646054675914046012726307949817110130309071750079947596928050669508135009782436075637532007 * (203939721585435856601088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) / ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2))) = N3.frac (23287516328852097383541029860078384289589631999869624959041871444407344165616873976049517587232817038388744355236604943858125724196271529958041) (40139804289844587167206390204264259315896663524435360875901753996101429050546991392758141722499150582458987149398876225452702920389461476121170132598784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40139804289844587167206390204264259315896663524435360875901753996101429050546991392758141722499150582458987149398876225452702920389461476121170132598784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (20069902144922293583603195102132129657948331762217680437950876998050714525273495696379070861249575291229493574699438112726351460194730738060585066299392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23287516328852097383541029860078384289589631999869624959041871444407344165616873976049517587232817038388744355236604943858125724196271529958041 : Int) * (20069902144922293583603195102132129657948331762217680437950876998050714525273495696379070861249575291229493574699438112726351460194730738060585066299392 : Int) = (23287516328852097383541029860078384289589631999869624959041871444407344165616873976049517587232817038388744355236604943858125724196271529958041 : Int) * 1 * 40139804289844587167206390204264259315896663524435360875901753996101429050546991392758141722499150582458987149398876225452702920389461476121170132598784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) / ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2)))) = N3.frac (23287516328852097383541029860078384289589631999869624959041871444407344165616873976049517587232817038388744355236604943858125724196271529958041) (20069902144922293583603195102132129657948331762217680437950876998050714525273495696379070861249575291229493574699438112726351460194730738060585066299392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G014082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G014082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G014082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G014082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((741928385053 : Int) * 274877906944 - (185482096263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G014082P04LogUp - q11EdgeS003G014082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (741928385052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (185482096263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (741928385052 : Int) = (1 : Int) * 1099511627776 * (185482096263 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G014082P04LogUp - q11EdgeS003G014082P04LogDown) / q11EdgeS003G014082P04LogDown) = N3.frac (1) (741928385052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20069902144922293583603195102132129657948331762217680437950876998050714525273495696379070861249575291229493574699438112726351460194730738060585066299392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-268272667243988492043513733275714981433853085454266370589510139828256757777295626596921012829137482186870233089607658894955400597144 : Int) * 20069902144922293583603195102132129657948331762217680437950876998050714525273495696379070861249575291229493574699438112726351460194730738060585066299392 - (23287516328852097383541029860078384289589631999869624959041871444407344165616873976049517587232817038388744355236604943858125724196271529958041 : Int) * 681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495) * (7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920 : Int) = (-3039525179339098828008499455214181817386602689131847047670848297612388761286211344258006000561042743181074925596070561042526895713994973653723462889406489 : Int) * 681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495 * 20069902144922293583603195102132129657948331762217680437950876998050714525273495696379070861249575291229493574699438112726351460194730738060585066299392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) / ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2))))) = N3.frac (-3039525179339098828008499455214181817386602689131847047670848297612388761286211344258006000561042743181074925596070561042526895713994973653723462889406489) (7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G014082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (736895783023365309685442935401999465781222126813297936307057156014397153113393387137026050718411110603652479768684737529720813004967816748936200192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3039525179339098828008499455214181817386602689131847047670848297612388761286211344258006000561042743181074925596070561042526895713994973653723462889406489 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920) * (736895783023365309685442935401999465781222126813297936307057156014397153113393387137026050718411110603652479768684737529720813004967816748936200192000000000000000000000 : Int) = (731682758977737800406392857692893896756603237559661736009477563203570066656450224039039955507198411076810226211497833813026136369294038132900473504117460980017598600503 : Int) * 7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) / ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2))))) + ((q11EdgeS003G014082P04LogK : Rat) * L2.lo)) = N3.frac (731682758977737800406392857692893896756603237559661736009477563203570066656450224039039955507198411076810226211497833813026136369294038132900473504117460980017598600503) (736895783023365309685442935401999465781222126813297936307057156014397153113393387137026050718411110603652479768684737529720813004967816748936200192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (20069902144922293583603195102132129657948331762217680437950876998050714525273495696379070861249575291229493574699438112726351460194730738060585066299392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-268272667243988492043513733275714981433853085454266370589510139828256757777295626596921012829137482186870233089607658894955400597144 : Int) * 20069902144922293583603195102132129657948331762217680437950876998050714525273495696379070861249575291229493574699438112726351460194730738060585066299392 + (23287516328852097383541029860078384289589631999869624959041871444407344165616873976049517587232817038388744355236604943858125724196271529958041 : Int) * 681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495) * (7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920 : Int) = (-3039525161407711254792384469887588825126246786147830407771237079150147749092556336733013039002914201011805806036737407510341088943238166022594384821714919 : Int) * 681987897125010413196627795190599038287623723011516536406433192235707824771178569772177367884949642887122695754406315047623223196495 * 20069902144922293583603195102132129657948331762217680437950876998050714525273495696379070861249575291229493574699438112726351460194730738060585066299392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) / ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2))))) = N3.frac (-3039525161407711254792384469887588825126246786147830407771237079150147749092556336733013039002914201011805806036737407510341088943238166022594384821714919) (7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (741928385052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (286181937992410482581008522752624811789263249201992850689299542379612040452973920115034899317818018041605741713306802718505381932406345709382416686120960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3039525161407711254792384469887588825126246786147830407771237079150147749092556336733013039002914201011805806036737407510341088943238166022594384821714919 : Int) * 741928385052 + (1 : Int) * 7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920) * (286181937992410482581008522752624811789263249201992850689299542379612040452973920115034899317818018041605741713306802718505381932406345709382416686120960 : Int) = (-112575005977677652634856085597701451044467976908376349821072882614749001548328589099635411565961753161322556515690577759931377526816173796568970024596517 : Int) * 7726912325795083029687230114320869918310107728453806968611087644249525092230295843105942281581086487123355026259283673399645312174971334153325250525265920 * 741928385052 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) / ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2))))) + ((q11EdgeS003G014082P04LogUp - q11EdgeS003G014082P04LogDown) / q11EdgeS003G014082P04LogDown)) = N3.frac (-112575005977677652634856085597701451044467976908376349821072882614749001548328589099635411565961753161322556515690577759931377526816173796568970024596517) (286181937992410482581008522752624811789263249201992850689299542379612040452973920115034899317818018041605741713306802718505381932406345709382416686120960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G014082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (286181937992410482581008522752624811789263249201992850689299542379612040452973920115034899317818018041605741713306802718505381932406345709382416686120960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (27292436408272789247608997607481461695600819511603627270631746519051746411607162486556520396978189281616758509951286575174844926109919138849488896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-112575005977677652634856085597701451044467976908376349821072882614749001548328589099635411565961753161322556515690577759931377526816173796568970024596517 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 286181937992410482581008522752624811789263249201992850689299542379612040452973920115034899317818018041605741713306802718505381932406345709382416686120960) * (27292436408272789247608997607481461695600819511603627270631746519051746411607162486556520396978189281616758509951286575174844926109919138849488896000000000000000000000 : Int) = (27099361506992644291885435811536124590060840667116822091975883680303150443896898040333332988328216024484815886586022060471652533348102929099764759982727828958779741931 : Int) * 286181937992410482581008522752624811789263249201992850689299542379612040452973920115034899317818018041605741713306802718505381932406345709382416686120960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) / ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2))))) + ((q11EdgeS003G014082P04LogUp - q11EdgeS003G014082P04LogDown) / q11EdgeS003G014082P04LogDown)) + ((q11EdgeS003G014082P04LogK : Rat) * L2.hi)) = N3.frac (27099361506992644291885435811536124590060840667116822091975883680303150443896898040333332988328216024484815886586022060471652533348102929099764759982727828958779741931) (27292436408272789247608997607481461695600819511603627270631746519051746411607162486556520396978189281616758509951286575174844926109919138849488896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (736895783023365309685442935401999465781222126813297936307057156014397153113393387137026050718411110603652479768684737529720813004967816748936200192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1091733349373 : Int) * 736895783023365309685442935401999465781222126813297936307057156014397153113393387137026050718411110603652479768684737529720813004967816748936200192000000000000000000000 ≤ (731682758977737800406392857692893896756603237559661736009477563203570066656450224039039955507198411076810226211497833813026136369294038132900473504117460980017598600503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 309084809932792350968339352418178050634990235070338568761629865981530198230001198856805992362123162463456120630802716332511064090209772413542480827314046365633062371328 rfl
  have hInt115 : (731682758977737800406392857692893896756603237559661736009477563203570066656450224039039955507198411076810226211497833813026136369294038132900473504117460980017598600503 : Int) * 1099511627776 < ((1091733349373 : Int)+1) * 736895783023365309685442935401999465781222126813297936307057156014397153113393387137026050718411110603652479768684737529720813004967816748936200192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427810973090572958717103582983821415146231891742959367545427290032866954883392188280220058356287948140196359137882021197209748914758044335393719364685953634366937628671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) / ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2))))) + ((q11EdgeS003G014082P04LogK : Rat) * L2.lo))) = N3.frac (1091733349373) 1099511627776 := root129_rdn_cert (1091733349373 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (27292436408272789247608997607481461695600819511603627270631746519051746411607162486556520396978189281616758509951286575174844926109919138849488896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1091733351927 : Int)-1) * 27292436408272789247608997607481461695600819511603627270631746519051746411607162486556520396978189281616758509951286575174844926109919138849488896000000000000000000000 < (27099361506992644291885435811536124590060840667116822091975883680303150443896898040333332988328216024484815886586022060471652533348102929099764759982727828958779741931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12906290359967858196597275200277458901024563433862086634204804722065354845932529184008464097917646651858399465993952547010957443103949905293807167242425257207011475455 rfl
  have hInt119 : (27099361506992644291885435811536124590060840667116822091975883680303150443896898040333332988328216024484815886586022060471652533348102929099764759982727828958779741931 : Int) * 1099511627776 ≤ (1091733351927 : Int) * 27292436408272789247608997607481461695600819511603627270631746519051746411607162486556520396978189281616758509951286575174844926109919138849488896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14386146048304931051011722407204002794576256077741540636426941796986391565674633302548056299060542629758359043957334028163887483005969233555681728757574742792988524544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) / ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2))))) + ((q11EdgeS003G014082P04LogUp - q11EdgeS003G014082P04LogDown) / q11EdgeS003G014082P04LogDown)) + ((q11EdgeS003G014082P04LogK : Rat) * L2.hi))) = N3.frac (1091733351927) 1099511627776 := root129_rup_cert (1091733351927 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G014082P04LogPositive.lo = N3.frac (1091733349373) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G014082P04LogPositive.hi = N3.frac (1091733351927) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1091733349373 : Int) * 1099511627776 = (1091733349373 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) / ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2))))) + ((q11EdgeS003G014082P04LogK : Rat) * L2.lo))) = q11EdgeS003G014082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1091733351927 : Int) * 1099511627776 = (1091733351927 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G014082P04LogY * q11EdgeS003G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P04LogY) * q11EdgeS003G014082P04LogP6) / ((1 : Rat) - (q11EdgeS003G014082P04LogY ^ 2))))) + ((q11EdgeS003G014082P04LogUp - q11EdgeS003G014082P04LogDown) / q11EdgeS003G014082P04LogDown)) + ((q11EdgeS003G014082P04LogK : Rat) * L2.hi))) = q11EdgeS003G014082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G014082P04LogValue : QI := ⟨((1091733349373 : Rat) / 1099511627776), ((1091733351927 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P04LogValue_exact : logI q11EdgeS003G014082P04LogArgument = q11EdgeS003G014082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082P04LogArgument q11EdgeS003G014082P04LogK q11EdgeS003G014082P04LogPositive q11EdgeS003G014082P04LogValue q11EdgeS003G014082P04LogK_exact q11EdgeS003G014082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P04LogArgument = N3.frac (111026987360402225023729913698767514572521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (111026987360402225023729913698767514572521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111026987360402225023729913698767514572520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P04LogPositive.lo = N3.frac (1091733349373) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G014082P04LogPositive.hi = N3.frac (1091733351927) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G014082P04LogValue.lo = N3.frac (1091733349373) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G014082P04LogValue.hi = N3.frac (1091733351927) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1091733349373 : Int) * 1099511627776 = (1091733349373 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G014082P04LogPositive.lo = q11EdgeS003G014082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1091733351927 : Int) * 1099511627776 = (1091733351927 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G014082P04LogPositive.hi = q11EdgeS003G014082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082P04AtanMagnitude : Rat := ((328744621085137619539 : Rat) / 54350358490000000000)
def q11EdgeS003G014082P04AtanReduced : Rat := ((54350358490000000000 : Rat) / 328744621085137619539)
def q11EdgeS003G014082P04AtanRatio : Rat := ((-111343187125137619539 : Rat) / 1369328842830550478156)
def q11EdgeS003G014082P04AtanDown : Rat := ((-89403746631 : Rat) / 1099511627776)
def q11EdgeS003G014082P04AtanUp : Rat := ((-44701873315 : Rat) / 549755813888)
def q11EdgeS003G014082P04AtanIndex : Nat := 1
theorem q11EdgeS003G014082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082P04AtanArgument = q11EdgeS003G014082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082P04AtanArgument = N3.frac (328744621085137619539) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (328744621085137619539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328744621085137619539 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082P04AtanMagnitude = N3.frac (328744621085137619539) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (328744621085137619539 : Int) * 54350358490000000000 = (328744621085137619539 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082P04AtanArgument = q11EdgeS003G014082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082P04AtanMagnitude = q11EdgeS003G014082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G014082P04AtanMagnitude = N3.frac (328744621085137619539) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (328744621085137619539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274394262595137619538 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (328744621085137619539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (328744621085137619539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (328744621085137619539 : Int) = (54350358490000000000 : Int) * 1 * (328744621085137619539 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082P04AtanMagnitude) = N3.frac (54350358490000000000) (328744621085137619539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082P04AtanReduced = N3.frac (54350358490000000000) (328744621085137619539) := rfl
  have hInt14 : (328744621085137619539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (328744621085137619539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 328744621085137619539 = (54350358490000000000 : Int) * 328744621085137619539 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082P04AtanMagnitude) = q11EdgeS003G014082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082P04AtanIndex_exact : atIdx q11EdgeS003G014082P04AtanReduced = q11EdgeS003G014082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G014082P04AtanReduced = N3.frac (54350358490000000000) (328744621085137619539) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (328744621085137619539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328744621085137619538 rfl
  have hInt12 : (1 : Int) * 328744621085137619539 ≤ (54350358490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106058246834862380461 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (328744621085137619539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328744621085137619538 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (54350358490000000000 : Int) * 8 < (3 : Int) * 328744621085137619539 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551430995335412858616 rfl
  have hBridge25 : q11EdgeS003G014082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G014082P04AtanIndex]
theorem q11EdgeS003G014082P04AtanRatio_exact : (q11EdgeS003G014082P04AtanReduced - (q11EdgeS003G014082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082P04AtanReduced * ((q11EdgeS003G014082P04AtanIndex : Rat) / 4)) = q11EdgeS003G014082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G014082P04AtanReduced = N3.frac (54350358490000000000) (328744621085137619539) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G014082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G014082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (328744621085137619539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1314978484340550478156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 4 - (1 : Int) * 328744621085137619539) * (1314978484340550478156 : Int) = (-111343187125137619539 : Int) * 328744621085137619539 * 4 := rfl
  have hBridge16 : (q11EdgeS003G014082P04AtanReduced - ((q11EdgeS003G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-111343187125137619539) (1314978484340550478156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (328744621085137619539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (328744621085137619539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (1 : Int) * (328744621085137619539 : Int) = (13587589622500000000 : Int) * 328744621085137619539 * 4 := rfl
  have hBridge22 : (q11EdgeS003G014082P04AtanReduced * ((q11EdgeS003G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (13587589622500000000) (328744621085137619539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (328744621085137619539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (328744621085137619539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 328744621085137619539 + (13587589622500000000 : Int) * 1) * (328744621085137619539 : Int) = (342332210707637619539 : Int) * 1 * 328744621085137619539 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082P04AtanReduced * ((q11EdgeS003G014082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (342332210707637619539) (328744621085137619539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1314978484340550478156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (328744621085137619539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1369328842830550478156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (342332210707637619539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-111343187125137619539 : Int) * 328744621085137619539 * (1369328842830550478156 : Int) = (-111343187125137619539 : Int) * 1314978484340550478156 * (342332210707637619539 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082P04AtanReduced - ((q11EdgeS003G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P04AtanReduced * ((q11EdgeS003G014082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-111343187125137619539) (1369328842830550478156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082P04AtanRatio = N3.frac (-111343187125137619539) (1369328842830550478156) := rfl
  have hInt35 : (1369328842830550478156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1369328842830550478156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-111343187125137619539 : Int) * 1369328842830550478156 = (-111343187125137619539 : Int) * 1369328842830550478156 := rfl
  have hBridge38 : ((q11EdgeS003G014082P04AtanReduced - ((q11EdgeS003G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P04AtanReduced * ((q11EdgeS003G014082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082P04AtanDown_exact : rdn q11EdgeS003G014082P04AtanRatio = q11EdgeS003G014082P04AtanDown := by
  have hBridge1 : q11EdgeS003G014082P04AtanRatio = N3.frac (-111343187125137619539) (1369328842830550478156) := rfl
  have hInt2 : 0 < (1369328842830550478156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-89403746631 : Int) * 1369328842830550478156 ≤ (-111343187125137619539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1215125947975251377172 rfl
  have hInt4 : (-111343187125137619539 : Int) * 1099511627776 < ((-89403746631 : Int)+1) * 1369328842830550478156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154202894855299100983 rfl
  have hBridge5 : (rdn q11EdgeS003G014082P04AtanRatio) = N3.frac (-89403746631) 1099511627776 := root129_rdn_cert (-89403746631 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89403746631 : Int) * 1099511627776 = (-89403746631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082P04AtanRatio) = q11EdgeS003G014082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082P04AtanUp_exact : rup q11EdgeS003G014082P04AtanRatio = q11EdgeS003G014082P04AtanUp := by
  have hBridge1 : q11EdgeS003G014082P04AtanRatio = N3.frac (-111343187125137619539) (1369328842830550478156) := rfl
  have hInt2 : 0 < (1369328842830550478156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-89403746630 : Int)-1) * 1369328842830550478156 < (-111343187125137619539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215125947975251377171 rfl
  have hInt4 : (-111343187125137619539 : Int) * 1099511627776 ≤ (-89403746630 : Int) * 1369328842830550478156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154202894855299100984 rfl
  have hBridge5 : (rup q11EdgeS003G014082P04AtanRatio) = N3.frac (-89403746630) 1099511627776 := root129_rup_cert (-89403746630 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P04AtanUp = N3.frac (-44701873315) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89403746630 : Int) * 549755813888 = (-44701873315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082P04AtanRatio) = q11EdgeS003G014082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082P04AtanH0 : Rat := ((991983818020572003844744294024548587945786252794651146974699437657700352443898953452937313849110674545613908198954003913357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G014082P04AtanH1 : Rat := ((819108048014755175691502717702231999577895240739461896126870557977574544439750785091243578650512169 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G014082P04AtanH2 : Rat := ((135408009673470467030012720734077555042427602264166745458370669292641512877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G014082P04AtanH3 : Rat := ((15994293066078873429140015064803272309837508535975 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G014082P04AtanH4 : Rat := ((13226246746555980527116487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G014082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P04AtanP1 : Rat := ((7993029911660043850161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G014082P04AtanP2 : Rat := ((63888527168692168395252608215477356619725921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G014082P04AtanP3 : Rat := ((510662908671261874188242199033685136965404113148821768257411723281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G014082P04AtanP4 : Rat := ((4081743903784717338874333541482156763847573660135806742789416256728478187549969159298241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G014082P04AtanP5 : Rat := ((32625501114687281755928126239279147554687404867133372188005376478908932089530720462283152782166570322514866801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G014082P04AtanP6 : Rat := ((260776606292593545855588305272424382612163193459201927736338611250797420270794139557275727032853861919053269097471156898494117404961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G014082P04AtanH6_exact : hsum (-q11EdgeS003G014082P04AtanDown ^ 2) 6 0 = q11EdgeS003G014082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge8 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (-7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082P04AtanH5_exact : hsum (-q11EdgeS003G014082P04AtanDown ^ 2) 5 1 = q11EdgeS003G014082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge8 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (-7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7993029911660043850161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH6)) = q11EdgeS003G014082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P04AtanDown ^ 2) 5 0 q11EdgeS003G014082P04AtanH6 q11EdgeS003G014082P04AtanH5 q11EdgeS003G014082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1e34b92d7a63e4db : q11EdgeS003G014082P04AtanH4 = N3.frac (13226246746555980527116487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanH4_exact : hsum (-q11EdgeS003G014082P04AtanDown ^ 2) 4 2 = q11EdgeS003G014082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge8 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (-7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P04AtanH4 = N3.frac (13226246746555980527116487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e34b92d7a63e4db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7993029911660043850161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7993029911660043850161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH5) = N3.frac (-7993029911660043850161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7993029911660043850161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13226246746555980527116487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH5)) = N3.frac (13226246746555980527116487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13226246746555980527116487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13226246746555980527116487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH5)) = q11EdgeS003G014082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P04AtanDown ^ 2) 4 1 q11EdgeS003G014082P04AtanH5 q11EdgeS003G014082P04AtanH4 q11EdgeS003G014082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_faa97fd0fa37362f : q11EdgeS003G014082P04AtanH3 = N3.frac (15994293066078873429140015064803272309837508535975) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanH3_exact : hsum (-q11EdgeS003G014082P04AtanDown ^ 2) 3 3 = q11EdgeS003G014082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge8 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (-7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P04AtanH3 = N3.frac (15994293066078873429140015064803272309837508535975) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_faa97fd0fa37362f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P04AtanH4 = N3.frac (13226246746555980527116487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e34b92d7a63e4db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7993029911660043850161 : Int) * (13226246746555980527116487 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11746420651579810157216870725120129482535633823 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH4) = N3.frac (-11746420651579810157216870725120129482535633823) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11746420651579810157216870725120129482535633823 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15994293066078873429140015064803272309837508535975 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH4)) = N3.frac (15994293066078873429140015064803272309837508535975) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15994293066078873429140015064803272309837508535975 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15994293066078873429140015064803272309837508535975 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH4)) = q11EdgeS003G014082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P04AtanDown ^ 2) 3 2 q11EdgeS003G014082P04AtanH4 q11EdgeS003G014082P04AtanH3 q11EdgeS003G014082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b6f38370776ee208 : q11EdgeS003G014082P04AtanH2 = N3.frac (135408009673470467030012720734077555042427602264166745458370669292641512877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanH2_exact : hsum (-q11EdgeS003G014082P04AtanDown ^ 2) 2 4 = q11EdgeS003G014082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge8 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (-7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P04AtanH2 = N3.frac (135408009673470467030012720734077555042427602264166745458370669292641512877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6f38370776ee208
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P04AtanH3 = N3.frac (15994293066078873429140015064803272309837508535975) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_faa97fd0fa37362f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7993029911660043850161 : Int) * (15994293066078873429140015064803272309837508535975 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-127842862893025269580237364625434135257731559051182863398601641378041975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH3) = N3.frac (-127842862893025269580237364625434135257731559051182863398601641378041975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-127842862893025269580237364625434135257731559051182863398601641378041975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135408009673470467030012720734077555042427602264166745458370669292641512877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH3)) = N3.frac (135408009673470467030012720734077555042427602264166745458370669292641512877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135408009673470467030012720734077555042427602264166745458370669292641512877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135408009673470467030012720734077555042427602264166745458370669292641512877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH3)) = q11EdgeS003G014082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P04AtanDown ^ 2) 2 3 q11EdgeS003G014082P04AtanH3 q11EdgeS003G014082P04AtanH2 q11EdgeS003G014082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_96b9f77a56912982 : q11EdgeS003G014082P04AtanH1 = N3.frac (819108048014755175691502717702231999577895240739461896126870557977574544439750785091243578650512169) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanH1_exact : hsum (-q11EdgeS003G014082P04AtanDown ^ 2) 1 5 = q11EdgeS003G014082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge8 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (-7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P04AtanH1 = N3.frac (819108048014755175691502717702231999577895240739461896126870557977574544439750785091243578650512169) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96b9f77a56912982
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P04AtanH2 = N3.frac (135408009673470467030012720734077555042427602264166745458370669292641512877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6f38370776ee208
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7993029911660043850161 : Int) * (135408009673470467030012720734077555042427602264166745458370669292641512877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1082320271598402010193546391015188181382000122616473434246820344660016661931942222532274940023197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH2) = N3.frac (-1082320271598402010193546391015188181382000122616473434246820344660016661931942222532274940023197) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1082320271598402010193546391015188181382000122616473434246820344660016661931942222532274940023197 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819108048014755175691502717702231999577895240739461896126870557977574544439750785091243578650512169 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH2)) = N3.frac (819108048014755175691502717702231999577895240739461896126870557977574544439750785091243578650512169) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819108048014755175691502717702231999577895240739461896126870557977574544439750785091243578650512169 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819108048014755175691502717702231999577895240739461896126870557977574544439750785091243578650512169 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH2)) = q11EdgeS003G014082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P04AtanDown ^ 2) 1 4 q11EdgeS003G014082P04AtanH2 q11EdgeS003G014082P04AtanH1 q11EdgeS003G014082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ceb3415a95a174cc : q11EdgeS003G014082P04AtanH0 = N3.frac (991983818020572003844744294024548587945786252794651146974699437657700352443898953452937313849110674545613908198954003913357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanH0_exact : hsum (-q11EdgeS003G014082P04AtanDown ^ 2) 0 6 = q11EdgeS003G014082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge8 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (-7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P04AtanH0 = N3.frac (991983818020572003844744294024548587945786252794651146974699437657700352443898953452937313849110674545613908198954003913357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ceb3415a95a174cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P04AtanH1 = N3.frac (819108048014755175691502717702231999577895240739461896126870557977574544439750785091243578650512169) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96b9f77a56912982
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7993029911660043850161 : Int) * (819108048014755175691502717702231999577895240739461896126870557977574544439750785091243578650512169 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2182385042887803172784587196610983671150477444599905465104414610448982032584906479476147163742390557208813010553781036403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH1) = N3.frac (-2182385042887803172784587196610983671150477444599905465104414610448982032584906479476147163742390557208813010553781036403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2182385042887803172784587196610983671150477444599905465104414610448982032584906479476147163742390557208813010553781036403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991983818020572003844744294024548587945786252794651146974699437657700352443898953452937313849110674545613908198954003913357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH1)) = N3.frac (991983818020572003844744294024548587945786252794651146974699437657700352443898953452937313849110674545613908198954003913357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991983818020572003844744294024548587945786252794651146974699437657700352443898953452937313849110674545613908198954003913357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991983818020572003844744294024548587945786252794651146974699437657700352443898953452937313849110674545613908198954003913357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P04AtanDown ^ 2)) * q11EdgeS003G014082P04AtanH1)) = q11EdgeS003G014082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P04AtanDown ^ 2) 0 5 q11EdgeS003G014082P04AtanH1 q11EdgeS003G014082P04AtanH0 q11EdgeS003G014082P04AtanH1_exact hBridge33
theorem q11EdgeS003G014082P04AtanP0_exact : (q11EdgeS003G014082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G014082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ebc5f8ba2f1e485a : q11EdgeS003G014082P04AtanP1 = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanP1_exact : (q11EdgeS003G014082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G014082P04AtanP1 = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebc5f8ba2f1e485a
  have hBridge2 : q11EdgeS003G014082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge10 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7993029911660043850161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P04AtanP0 * (q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7993029911660043850161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7993029911660043850161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P04AtanP0 * (q11EdgeS003G014082P04AtanDown ^ 2)) = q11EdgeS003G014082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04AtanDown ^ 2) 0 q11EdgeS003G014082P04AtanP0 q11EdgeS003G014082P04AtanP1 q11EdgeS003G014082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8e0b3a16b0fe5612 : q11EdgeS003G014082P04AtanP2 = N3.frac (63888527168692168395252608215477356619725921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanP2_exact : (q11EdgeS003G014082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G014082P04AtanP2 = N3.frac (63888527168692168395252608215477356619725921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e0b3a16b0fe5612
  have hBridge2 : q11EdgeS003G014082P04AtanP1 = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebc5f8ba2f1e485a
  have hBridge3 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge10 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7993029911660043850161 : Int) * (7993029911660043850161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (63888527168692168395252608215477356619725921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P04AtanP1 * (q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (63888527168692168395252608215477356619725921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63888527168692168395252608215477356619725921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (63888527168692168395252608215477356619725921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P04AtanP1 * (q11EdgeS003G014082P04AtanDown ^ 2)) = q11EdgeS003G014082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04AtanDown ^ 2) 1 q11EdgeS003G014082P04AtanP1 q11EdgeS003G014082P04AtanP2 q11EdgeS003G014082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04d7d1d789847ddd : q11EdgeS003G014082P04AtanP3 = N3.frac (510662908671261874188242199033685136965404113148821768257411723281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanP3_exact : (q11EdgeS003G014082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G014082P04AtanP3 = N3.frac (510662908671261874188242199033685136965404113148821768257411723281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04d7d1d789847ddd
  have hBridge2 : q11EdgeS003G014082P04AtanP2 = N3.frac (63888527168692168395252608215477356619725921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e0b3a16b0fe5612
  have hBridge3 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge10 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63888527168692168395252608215477356619725921 : Int) * (7993029911660043850161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (510662908671261874188242199033685136965404113148821768257411723281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P04AtanP2 * (q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (510662908671261874188242199033685136965404113148821768257411723281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (510662908671261874188242199033685136965404113148821768257411723281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (510662908671261874188242199033685136965404113148821768257411723281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P04AtanP2 * (q11EdgeS003G014082P04AtanDown ^ 2)) = q11EdgeS003G014082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04AtanDown ^ 2) 2 q11EdgeS003G014082P04AtanP2 q11EdgeS003G014082P04AtanP3 q11EdgeS003G014082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d778cd2c65560820 : q11EdgeS003G014082P04AtanP4 = N3.frac (4081743903784717338874333541482156763847573660135806742789416256728478187549969159298241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanP4_exact : (q11EdgeS003G014082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G014082P04AtanP4 = N3.frac (4081743903784717338874333541482156763847573660135806742789416256728478187549969159298241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d778cd2c65560820
  have hBridge2 : q11EdgeS003G014082P04AtanP3 = N3.frac (510662908671261874188242199033685136965404113148821768257411723281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04d7d1d789847ddd
  have hBridge3 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge10 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (510662908671261874188242199033685136965404113148821768257411723281 : Int) * (7993029911660043850161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4081743903784717338874333541482156763847573660135806742789416256728478187549969159298241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P04AtanP3 * (q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (4081743903784717338874333541482156763847573660135806742789416256728478187549969159298241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4081743903784717338874333541482156763847573660135806742789416256728478187549969159298241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4081743903784717338874333541482156763847573660135806742789416256728478187549969159298241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P04AtanP3 * (q11EdgeS003G014082P04AtanDown ^ 2)) = q11EdgeS003G014082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04AtanDown ^ 2) 3 q11EdgeS003G014082P04AtanP3 q11EdgeS003G014082P04AtanP4 q11EdgeS003G014082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b925d2f9c9c36f24 : q11EdgeS003G014082P04AtanP5 = N3.frac (32625501114687281755928126239279147554687404867133372188005376478908932089530720462283152782166570322514866801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanP5_exact : (q11EdgeS003G014082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G014082P04AtanP5 = N3.frac (32625501114687281755928126239279147554687404867133372188005376478908932089530720462283152782166570322514866801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b925d2f9c9c36f24
  have hBridge2 : q11EdgeS003G014082P04AtanP4 = N3.frac (4081743903784717338874333541482156763847573660135806742789416256728478187549969159298241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d778cd2c65560820
  have hBridge3 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge10 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4081743903784717338874333541482156763847573660135806742789416256728478187549969159298241 : Int) * (7993029911660043850161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32625501114687281755928126239279147554687404867133372188005376478908932089530720462283152782166570322514866801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P04AtanP4 * (q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (32625501114687281755928126239279147554687404867133372188005376478908932089530720462283152782166570322514866801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32625501114687281755928126239279147554687404867133372188005376478908932089530720462283152782166570322514866801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32625501114687281755928126239279147554687404867133372188005376478908932089530720462283152782166570322514866801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P04AtanP4 * (q11EdgeS003G014082P04AtanDown ^ 2)) = q11EdgeS003G014082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04AtanDown ^ 2) 4 q11EdgeS003G014082P04AtanP4 q11EdgeS003G014082P04AtanP5 q11EdgeS003G014082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e439437d6b6a0172 : q11EdgeS003G014082P04AtanP6 = N3.frac (260776606292593545855588305272424382612163193459201927736338611250797420270794139557275727032853861919053269097471156898494117404961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanP6_exact : (q11EdgeS003G014082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G014082P04AtanP6 = N3.frac (260776606292593545855588305272424382612163193459201927736338611250797420270794139557275727032853861919053269097471156898494117404961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e439437d6b6a0172
  have hBridge2 : q11EdgeS003G014082P04AtanP5 = N3.frac (32625501114687281755928126239279147554687404867133372188005376478908932089530720462283152782166570322514866801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b925d2f9c9c36f24
  have hBridge3 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89403746631 : Int) * (-89403746631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993029911660043850161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P04AtanDown ^ 2) = (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanDown) := pow_two q11EdgeS003G014082P04AtanDown
  have hBridge10 : (q11EdgeS003G014082P04AtanDown ^ 2) = N3.frac (7993029911660043850161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32625501114687281755928126239279147554687404867133372188005376478908932089530720462283152782166570322514866801 : Int) * (7993029911660043850161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (260776606292593545855588305272424382612163193459201927736338611250797420270794139557275727032853861919053269097471156898494117404961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P04AtanP5 * (q11EdgeS003G014082P04AtanDown ^ 2)) = N3.frac (260776606292593545855588305272424382612163193459201927736338611250797420270794139557275727032853861919053269097471156898494117404961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260776606292593545855588305272424382612163193459201927736338611250797420270794139557275727032853861919053269097471156898494117404961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (260776606292593545855588305272424382612163193459201927736338611250797420270794139557275727032853861919053269097471156898494117404961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P04AtanP5 * (q11EdgeS003G014082P04AtanDown ^ 2)) = q11EdgeS003G014082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P04AtanDown ^ 2) 5 q11EdgeS003G014082P04AtanP5 q11EdgeS003G014082P04AtanP6 q11EdgeS003G014082P04AtanP5_exact hBridge19
def q11EdgeS003G014082P04AtanSeries : QI := ⟨((-1393809153130772844501253662028007657923766647987680080154877588322158902287339396822873700663947571379413891687912801972229726069008414838400086791022922347431 : Rat) / (5005 * 2 ^ 520)), ((-1393809153115130540914582189103251098837992633293989039831972532961410060785214056972190652888195592816699680652513295290582713339933976489914652755705783995481 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G014082P04AtanShifted : QI := ⟨((268432383803445817515143313965727933101274534017312456062628397070134019079057658906643955159763509488243560195255953462274295968600996004682440354837753363003208814240989961 : Rat) / (477313995361328125 * 2 ^ 520)), ((268432383804937583836423772913263472795989883996054427400455944051751573274094034854968796793432146487715951518050875979031152960138929358388917480506824575221677767525924087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G014082P04AtanPositive : QI := ⟨((2305053502690673186160572741294003022418391539774159634587075425578539221635317259879320752950999781455248140259488356733216537646497970131289279406005946996276646647156966153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2305053502692164952490044860237798657142814896969212672803325119280379545466035572476306169410171116528315914988328854403243488565065122562696322716181096404611070240734313719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G014082P04AtanValue : QI := ⟨((1546959425813 : Rat) / 1099511627776), ((1546959425815 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6028b93741e222c1 : q11EdgeS003G014082P04AtanSeries.lo = N3.frac (-1393809153130772844501253662028007657923766647987680080154877588322158902287339396822873700663947571379413891687912801972229726069008414838400086791022922347431) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e725048be20b9cc : q11EdgeS003G014082P04AtanSeries.hi = N3.frac (-1393809153115130540914582189103251098837992633293989039831972532961410060785214056972190652888195592816699680652513295290582713339933976489914652755705783995481) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanSeries_exact : atser q11EdgeS003G014082P04AtanRatio = q11EdgeS003G014082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082P04AtanRatio q11EdgeS003G014082P04AtanDown q11EdgeS003G014082P04AtanUp q11EdgeS003G014082P04AtanH0 q11EdgeS003G014082P04AtanP6 q11EdgeS003G014082P04AtanSeries
    q11EdgeS003G014082P04AtanDown_exact q11EdgeS003G014082P04AtanUp_exact q11EdgeS003G014082P04AtanH0_exact q11EdgeS003G014082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P04AtanDown = N3.frac (-89403746631) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082P04AtanUp = N3.frac (-44701873315) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G014082P04AtanH0 = N3.frac (991983818020572003844744294024548587945786252794651146974699437657700352443898953452937313849110674545613908198954003913357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ceb3415a95a174cc
  have hBridge7 : q11EdgeS003G014082P04AtanP6 = N3.frac (260776606292593545855588305272424382612163193459201927736338611250797420270794139557275727032853861919053269097471156898494117404961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e439437d6b6a0172
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-89403746631 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89403746630 rfl
  have hBridge11 : q11EdgeS003G014082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-89403746631 : Int) * (991983818020572003844744294024548587945786252794651146974699437657700352443898953452937313849110674545613908198954003913357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-88687069928363231377427476723953709250853894908935906816159570691727222416013743676272470190091618111753566900968977305092751704650267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanH0) = N3.frac (-88687069928363231377427476723953709250853894908935906816159570691727222416013743676272470190091618111753566900968977305092751704650267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G014082P04AtanDown) = N3.frac (89403746631) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-89403746631) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (89403746631 : Int) * (260776606292593545855588305272424382612163193459201927736338611250797420270794139557275727032853861919053269097471156898494117404961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23314405636275073625538896960022510934164440086850325582806388571888698558598502662138333612251584083860897901782573354183415857917100466436391 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G014082P04AtanDown) * q11EdgeS003G014082P04AtanP6) = N3.frac (23314405636275073625538896960022510934164440086850325582806388571888698558598502662138333612251584083860897901782573354183415857917100466436391) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (23314405636275073625538896960022510934164440086850325582806388571888698558598502662138333612251584083860897901782573354183415857917100466436391 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23314405636275073625538896960022510934164440086850325582806388571888698558598502662138333612251584083860897901782573354183415857917100466436391 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G014082P04AtanDown) * q11EdgeS003G014082P04AtanP6) / (13 : Rat)) = N3.frac (23314405636275073625538896960022510934164440086850325582806388571888698558598502662138333612251584083860897901782573354183415857917100466436391) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-88687069928363231377427476723953709250853894908935906816159570691727222416013743676272470190091618111753566900968977305092751704650267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23314405636275073625538896960022510934164440086850325582806388571888698558598502662138333612251584083860897901782573354183415857917100466436391 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1393809153130772844501253662028007657923766647987680080154877588322158902287339396822873700663947571379413891687912801972229726069008414838400086791022922347431 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanH0) - (((-q11EdgeS003G014082P04AtanDown) * q11EdgeS003G014082P04AtanP6) / (13 : Rat))) = N3.frac (-1393809153130772844501253662028007657923766647987680080154877588322158902287339396822873700663947571379413891687912801972229726069008414838400086791022922347431) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-88687069928363231377427476723953709250853894908935906816159570691727222416013743676272470190091618111753566900968977305092751704650267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23314405636275073625538896960022510934164440086850325582806388571888698558598502662138333612251584083860897901782573354183415857917100466436391 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1393809153130754892408913730221315992973107430654260773536010713571460141368139042524983579816897724862532457968168229080845353487525693608189490623663766326361 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanH0) + (((-q11EdgeS003G014082P04AtanDown) * q11EdgeS003G014082P04AtanP6) / (13 : Rat))) = N3.frac (-1393809153130754892408913730221315992973107430654260773536010713571460141368139042524983579816897724862532457968168229080845353487525693608189490623663766326361) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-44701873315 : Int) * 1099511627776 - (-89403746631 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G014082P04AtanUp - q11EdgeS003G014082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1393809153130754892408913730221315992973107430654260773536010713571460141368139042524983579816897724862532457968168229080845353487525693608189490623663766326361 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1393809153115130540914582189103251098837992633293989039831972532961410060785214056972190652888195592816699680652513295290582713339933976489914652755705783995481 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanH0) + (((-q11EdgeS003G014082P04AtanDown) * q11EdgeS003G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P04AtanUp - q11EdgeS003G014082P04AtanDown)) = N3.frac (-1393809153115130540914582189103251098837992633293989039831972532961410060785214056972190652888195592816699680652513295290582713339933976489914652755705783995481) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G014082P04AtanSeries.lo = N3.frac (-1393809153130772844501253662028007657923766647987680080154877588322158902287339396822873700663947571379413891687912801972229726069008414838400086791022922347431) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6028b93741e222c1
  have hBridge53 : q11EdgeS003G014082P04AtanSeries.hi = N3.frac (-1393809153115130540914582189103251098837992633293989039831972532961410060785214056972190652888195592816699680652513295290582713339933976489914652755705783995481) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e725048be20b9cc
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1393809153130772844501253662028007657923766647987680080154877588322158902287339396822873700663947571379413891687912801972229726069008414838400086791022922347431 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1393809153130772844501253662028007657923766647987680080154877588322158902287339396822873700663947571379413891687912801972229726069008414838400086791022922347431 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanH0) - (((-q11EdgeS003G014082P04AtanDown) * q11EdgeS003G014082P04AtanP6) / (13 : Rat))) = q11EdgeS003G014082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1393809153115130540914582189103251098837992633293989039831972532961410060785214056972190652888195592816699680652513295290582713339933976489914652755705783995481 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1393809153115130540914582189103251098837992633293989039831972532961410060785214056972190652888195592816699680652513295290582713339933976489914652755705783995481 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G014082P04AtanDown * q11EdgeS003G014082P04AtanH0) + (((-q11EdgeS003G014082P04AtanDown) * q11EdgeS003G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P04AtanUp - q11EdgeS003G014082P04AtanDown)) = q11EdgeS003G014082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c215119d023c2c68 : q11EdgeS003G014082P04AtanShifted.lo = N3.frac (268432383803445817515143313965727933101274534017312456062628397070134019079057658906643955159763509488243560195255953462274295968600996004682440354837753363003208814240989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c881e3e2eae1eab : q11EdgeS003G014082P04AtanShifted.hi = N3.frac (268432383804937583836423772913263472795989883996054427400455944051751573274094034854968796793432146487715951518050875979031152960138929358388917480506824575221677767525924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanShifted_exact : atanS q11EdgeS003G014082P04AtanReduced = q11EdgeS003G014082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082P04AtanReduced q11EdgeS003G014082P04AtanRatio q11EdgeS003G014082P04AtanIndex q11EdgeS003G014082P04AtanSeries q11EdgeS003G014082P04AtanShifted
    q11EdgeS003G014082P04AtanIndex_exact q11EdgeS003G014082P04AtanRatio_exact q11EdgeS003G014082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G014082P04AtanSeries.lo = N3.frac (-1393809153130772844501253662028007657923766647987680080154877588322158902287339396822873700663947571379413891687912801972229726069008414838400086791022922347431) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6028b93741e222c1
  have hBridge9 : q11EdgeS003G014082P04AtanSeries.hi = N3.frac (-1393809153115130540914582189103251098837992633293989039831972532961410060785214056972190652888195592816699680652513295290582713339933976489914652755705783995481) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e725048be20b9cc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1393809153130772844501253662028007657923766647987680080154877588322158902287339396822873700663947571379413891687912801972229726069008414838400086791022922347431 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (268432383803445817515143313965727933101274534017312456062628397070134019079057658906643955159763509488243560195255953462274295968600996004682440354837753363003208814240989961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G014082P04AtanSeries.lo) = N3.frac (268432383803445817515143313965727933101274534017312456062628397070134019079057658906643955159763509488243560195255953462274295968600996004682440354837753363003208814240989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1393809153115130540914582189103251098837992633293989039831972532961410060785214056972190652888195592816699680652513295290582713339933976489914652755705783995481 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (268432383804937583836423772913263472795989883996054427400455944051751573274094034854968796793432146487715951518050875979031152960138929358388917480506824575221677767525924087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G014082P04AtanSeries.hi) = N3.frac (268432383804937583836423772913263472795989883996054427400455944051751573274094034854968796793432146487715951518050875979031152960138929358388917480506824575221677767525924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G014082P04AtanShifted.lo = N3.frac (268432383803445817515143313965727933101274534017312456062628397070134019079057658906643955159763509488243560195255953462274295968600996004682440354837753363003208814240989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c215119d023c2c68
  have hBridge21 : q11EdgeS003G014082P04AtanShifted.hi = N3.frac (268432383804937583836423772913263472795989883996054427400455944051751573274094034854968796793432146487715951518050875979031152960138929358388917480506824575221677767525924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c881e3e2eae1eab
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (268432383803445817515143313965727933101274534017312456062628397070134019079057658906643955159763509488243560195255953462274295968600996004682440354837753363003208814240989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (268432383803445817515143313965727933101274534017312456062628397070134019079057658906643955159763509488243560195255953462274295968600996004682440354837753363003208814240989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G014082P04AtanSeries.lo) = q11EdgeS003G014082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (268432383804937583836423772913263472795989883996054427400455944051751573274094034854968796793432146487715951518050875979031152960138929358388917480506824575221677767525924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (268432383804937583836423772913263472795989883996054427400455944051751573274094034854968796793432146487715951518050875979031152960138929358388917480506824575221677767525924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G014082P04AtanSeries.hi) = q11EdgeS003G014082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G014082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_41160b6449179656 : q11EdgeS003G014082P04AtanPositive.lo = N3.frac (2305053502690673186160572741294003022418391539774159634587075425578539221635317259879320752950999781455248140259488356733216537646497970131289279406005946996276646647156966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f83fcc05666e894 : q11EdgeS003G014082P04AtanPositive.hi = N3.frac (2305053502692164952490044860237798657142814896969212672803325119280379545466035572476306169410171116528315914988328854403243488565065122562696322716181096404611070240734313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P04AtanPositive_exact : atanP q11EdgeS003G014082P04AtanMagnitude = q11EdgeS003G014082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082P04AtanMagnitude q11EdgeS003G014082P04AtanReduced q11EdgeS003G014082P04AtanShifted q11EdgeS003G014082P04AtanPositive
    q11EdgeS003G014082P04AtanReduced_exact q11EdgeS003G014082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P04AtanMagnitude = N3.frac (328744621085137619539) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (328744621085137619539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274394262595137619538 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082P04AtanShifted.lo = N3.frac (268432383803445817515143313965727933101274534017312456062628397070134019079057658906643955159763509488243560195255953462274295968600996004682440354837753363003208814240989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c215119d023c2c68
  have hBridge24 : q11EdgeS003G014082P04AtanShifted.hi = N3.frac (268432383804937583836423772913263472795989883996054427400455944051751573274094034854968796793432146487715951518050875979031152960138929358388917480506824575221677767525924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c881e3e2eae1eab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (268432383804937583836423772913263472795989883996054427400455944051751573274094034854968796793432146487715951518050875979031152960138929358388917480506824575221677767525924087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2305053502690673186160572741294003022418391539774159634587075425578539221635317259879320752950999781455248140259488356733216537646497970131289279406005946996276646647156966153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P04AtanShifted.hi) = N3.frac (2305053502690673186160572741294003022418391539774159634587075425578539221635317259879320752950999781455248140259488356733216537646497970131289279406005946996276646647156966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (268432383803445817515143313965727933101274534017312456062628397070134019079057658906643955159763509488243560195255953462274295968600996004682440354837753363003208814240989961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2305053502692164952490044860237798657142814896969212672803325119280379545466035572476306169410171116528315914988328854403243488565065122562696322716181096404611070240734313719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P04AtanShifted.lo) = N3.frac (2305053502692164952490044860237798657142814896969212672803325119280379545466035572476306169410171116528315914988328854403243488565065122562696322716181096404611070240734313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082P04AtanPositive.lo = N3.frac (2305053502690673186160572741294003022418391539774159634587075425578539221635317259879320752950999781455248140259488356733216537646497970131289279406005946996276646647156966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41160b6449179656
  have hBridge46 : q11EdgeS003G014082P04AtanPositive.hi = N3.frac (2305053502692164952490044860237798657142814896969212672803325119280379545466035572476306169410171116528315914988328854403243488565065122562696322716181096404611070240734313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f83fcc05666e894
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2305053502690673186160572741294003022418391539774159634587075425578539221635317259879320752950999781455248140259488356733216537646497970131289279406005946996276646647156966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2305053502690673186160572741294003022418391539774159634587075425578539221635317259879320752950999781455248140259488356733216537646497970131289279406005946996276646647156966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P04AtanShifted.hi) = q11EdgeS003G014082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2305053502692164952490044860237798657142814896969212672803325119280379545466035572476306169410171116528315914988328854403243488565065122562696322716181096404611070240734313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2305053502692164952490044860237798657142814896969212672803325119280379545466035572476306169410171116528315914988328854403243488565065122562696322716181096404611070240734313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P04AtanShifted.lo) = q11EdgeS003G014082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082P04AtanValue_exact : atanI q11EdgeS003G014082P04AtanArgument = q11EdgeS003G014082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082P04AtanArgument q11EdgeS003G014082P04AtanMagnitude q11EdgeS003G014082P04AtanPositive q11EdgeS003G014082P04AtanValue
    q11EdgeS003G014082P04AtanMagnitude_exact q11EdgeS003G014082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P04AtanArgument = N3.frac (328744621085137619539) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (328744621085137619539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328744621085137619539 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P04AtanPositive.lo = N3.frac (2305053502690673186160572741294003022418391539774159634587075425578539221635317259879320752950999781455248140259488356733216537646497970131289279406005946996276646647156966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41160b6449179656
  have hBridge10 : q11EdgeS003G014082P04AtanPositive.hi = N3.frac (2305053502692164952490044860237798657142814896969212672803325119280379545466035572476306169410171116528315914988328854403243488565065122562696322716181096404611070240734313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f83fcc05666e894
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1546959425813 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2305053502690673186160572741294003022418391539774159634587075425578539221635317259879320752950999781455248140259488356733216537646497970131289279406005946996276646647156966153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 224803816264806414018094518036228069061933034688667847586736594472420857816872337601490872071346662366989077967625650278378550530504606214703260131688222230328577462766665728 rfl
  have hInt13 : (2305053502690673186160572741294003022418391539774159634587075425578539221635317259879320752950999781455248140259488356733216537646497970131289279406005946996276646647156966153 : Int) * 1099511627776 < ((1546959425813 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1413528182987212591923506925225985306622496309355886079549650735259694107283667277117585809137768368287029707438218165261734686370711033008487667926794465769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G014082P04AtanPositive.lo) = N3.frac (1546959425813) 1099511627776 := root129_rdn_cert (1546959425813 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1546959425815 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2305053502692164952490044860237798657142814896969212672803325119280379545466035572476306169410171116528315914988328854403243488565065122562696322716181096404611070240734313719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226686242192105630777117266507849345864951274447150136622218926688361647559773844439151061130100521790462898803049965002093505050763342993522121694990920579257458715938258943 rfl
  have hInt17 : (2305053502692164952490044860237798657142814896969212672803325119280379545466035572476306169410171116528315914988328854403243488565065122562696322716181096404611070240734313719 : Int) * 1099511627776 ≤ (1546959425815 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1411645757059913375164484176754364029819478069597403790514168403043753317540765770279925620079014508863555886602793850538019731850452296229668806363491767420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G014082P04AtanPositive.hi) = N3.frac (1546959425815) 1099511627776 := root129_rup_cert (1546959425815 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082P04AtanValue.lo = N3.frac (1546959425813) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G014082P04AtanValue.hi = N3.frac (1546959425815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1546959425813 : Int) * 1099511627776 = (1546959425813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082P04AtanPositive.lo) = q11EdgeS003G014082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1546959425815 : Int) * 1099511627776 = (1546959425815 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082P04AtanPositive.hi) = q11EdgeS003G014082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082P04 : EV := ⟨⟨((-482850356851 : Rat) / 1099511627776), ((-120712588695 : Rat) / 274877906944)⟩, ⟨((1091733349373 : Rat) / 2199023255552), ((1091733351927 : Rat) / 2199023255552)⟩, ⟨((1546959425813 : Rat) / 1099511627776), ((1546959425815 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G014082P04AtU_exact : edge q11EdgeS003G014082P04U q11EdgeS003G014082Y = q11EdgeS003G014082P04 := by
  refine q11Edge082_exact q11EdgeS003G014082P04U q11EdgeS003G014082Y q11EdgeS003G014082P04LogArgument q11EdgeS003G014082P04AtanArgument q11EdgeS003G014082P04LogValue q11EdgeS003G014082P04AtanValue q11EdgeS003G014082P04
    q11EdgeS003G014082P04LogArgument_exact q11EdgeS003G014082P04AtanArgument_exact q11EdgeS003G014082P04LogValue_exact q11EdgeS003G014082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P04U = N3.frac (328744621085137619539) (202816461802779805000) := rfl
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
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (328744621085137619539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328744621085137619539 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082P04LogValue.lo = N3.frac (1091733349373) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G014082P04LogValue.hi = N3.frac (1091733351927) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1091733349373 : Int) * (2199023255552 : Int) = (1091733349373 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.lo) = N3.frac (1091733349373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1091733351927 : Int) * (2199023255552 : Int) = (1091733351927 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.hi) = N3.frac (1091733351927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082P04AtanValue.lo = N3.frac (1546959425813) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G014082P04AtanValue.hi = N3.frac (1546959425815) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1091733349373 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1107289906179 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1107289906179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (328744621085137619539 : Int) * (-1107289906179 : Int) * (445998116113086701754499727360000 : Int) = (-364015600638212939910642707231481 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.lo) - (1 : Rat))) = N3.frac (-364015600638212939910642707231481) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (1546959425813 : Int) * (348436028213348985745702912 : Int) = (131371561503782983909953125 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082P04AtanValue.lo) = N3.frac (131371561503782983909953125) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-364015600638212939910642707231481 : Int) * 348436028213348985745702912 + (131371561503782983909953125 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (-195860001913370720505902707231481 : Int) * 445998116113086701754499727360000 * 348436028213348985745702912 := rfl
  have hBridge57 : ((q11EdgeS003G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P04AtanValue.lo)) = N3.frac (-195860001913370720505902707231481) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1091733351927 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1107289903625 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1107289903625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3567984928904693614035997818880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (328744621085137619539 : Int) * (-1107289903625 : Int) * (3567984928904693614035997818880 : Int) = (-2912124798388793421273609815431 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2912124798388793421273609815431) (3567984928904693614035997818880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (1546959425815 : Int) * (348436028213348985745702912 : Int) = (131371561503952828780234375 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082P04AtanValue.hi) = N3.frac (131371561503952828780234375) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3567984928904693614035997818880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3567984928904693614035997818880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2912124798388793421273609815431 : Int) * 348436028213348985745702912 + (131371561503952828780234375 : Int) * 3567984928904693614035997818880) * (3567984928904693614035997818880 : Int) = (-1566880008588316454564009815431 : Int) * 3567984928904693614035997818880 * 348436028213348985745702912 := rfl
  have hBridge77 : ((q11EdgeS003G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P04AtanValue.hi)) = N3.frac (-1566880008588316454564009815431) (3567984928904693614035997818880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-482850356851 : Int) * 445998116113086701754499727360000 ≤ (-195860001913370720505902707231481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96931570879773306387367402143744 rfl
  have hInt80 : (-195860001913370720505902707231481 : Int) * 1099511627776 < ((-482850356851 : Int)+1) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349066545233313395367132325216255 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P04AtanValue.lo))) = N3.frac (-482850356851) 1099511627776 := root129_rdn_cert (-482850356851 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3567984928904693614035997818880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-482850354780 : Int)-1) * 3567984928904693614035997818880 < (-1566880008588316454564009815431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2279688460307051601370047053823 rfl
  have hInt84 : (-1566880008588316454564009815431 : Int) * 1099511627776 ≤ (-482850354780 : Int) * 3567984928904693614035997818880 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1288296468597642012665950765056 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P04AtanValue.hi))) = N3.frac (-482850354780) 1099511627776 := root129_rup_cert (-482850354780 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082P04.g.lo = N3.frac (-482850356851) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-482850356851 : Int) * 1099511627776 = (-482850356851 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P04AtanValue.lo))) = q11EdgeS003G014082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082P04.g.hi = N3.frac (-120712588695) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-482850354780 : Int) * 274877906944 = (-120712588695 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P04AtanValue.hi))) = q11EdgeS003G014082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082P04.l.lo = N3.frac (1091733349373) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1091733349373 : Int) * 2199023255552 = (1091733349373 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.lo) = q11EdgeS003G014082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082P04.l.hi = N3.frac (1091733351927) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1091733351927 : Int) * 2199023255552 = (1091733351927 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P04LogValue.hi) = q11EdgeS003G014082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082P04.a.lo = N3.frac (1546959425813) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1546959425813 : Int) * 1099511627776 = (1546959425813 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G014082P04AtanValue.lo = q11EdgeS003G014082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082P04.a.hi = N3.frac (1546959425815) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1546959425815 : Int) * 1099511627776 = (1546959425815 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G014082P04AtanValue.hi = q11EdgeS003G014082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082P04_exact : edge (q11EdgeS003G014082X - pinnedEdge 4) q11EdgeS003G014082Y = q11EdgeS003G014082P04 := by
  rw [q11EdgeS003G014082P04U_exact]
  exact q11EdgeS003G014082P04AtU_exact

end Li2Lean.P0.Q11Data
end
