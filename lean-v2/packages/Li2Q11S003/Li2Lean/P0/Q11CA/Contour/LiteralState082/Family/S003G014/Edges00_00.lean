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
def q11EdgeS003G014082P00U : Rat := ((430152851986527522039 : Rat) / 202816461802779805000)
def q11EdgeS003G014082P00LogArgument : Rat := ((187985437540134969443418918118409630717521 : Rat) / 41134517178198439669195625315838025000000)
def q11EdgeS003G014082P00AtanArgument : Rat := ((430152851986527522039 : Rat) / 54350358490000000000)
theorem q11EdgeS003G014082P00U_exact : q11EdgeS003G014082X - pinnedEdge 0 = q11EdgeS003G014082P00U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 32 - (8 : Int) * 202816461802779805000) * (202816461802779805000 : Int) = (430152851986527522039 : Int) * 202816461802779805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G014082X - pinnedEdge 0) = N3.frac (430152851986527522039) (202816461802779805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082P00U = N3.frac (430152851986527522039) (202816461802779805000) := rfl
  have hInt9 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (430152851986527522039 : Int) * 202816461802779805000 = (430152851986527522039 : Int) * 202816461802779805000 := rfl
  have hBridge12 : (q11EdgeS003G014082X - pinnedEdge 0) = q11EdgeS003G014082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082P00LogArgument_exact : q11EdgeS003G014082P00U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082P00LogArgument := by
  have hBridge1 : q11EdgeS003G014082P00U = N3.frac (430152851986527522039) (202816461802779805000) := rfl
  have hInt2 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (430152851986527522039 : Int) * (430152851986527522039 : Int) * (41134517178198439669195625315838025000000 : Int) = (185031476072143454363318918118409630717521 : Int) * 202816461802779805000 * 202816461802779805000 := rfl
  have hBridge6 : (q11EdgeS003G014082P00U * q11EdgeS003G014082P00U) = N3.frac (185031476072143454363318918118409630717521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00U ^ 2) = (q11EdgeS003G014082P00U * q11EdgeS003G014082P00U) := pow_two q11EdgeS003G014082P00U
  have hBridge8 : (q11EdgeS003G014082P00U ^ 2) = N3.frac (185031476072143454363318918118409630717521) (41134517178198439669195625315838025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((185031476072143454363318918118409630717521 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 41134517178198439669195625315838025000000) * (41134517178198439669195625315838025000000 : Int) = (187985437540134969443418918118409630717521 : Int) * 41134517178198439669195625315838025000000 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082P00U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (187985437540134969443418918118409630717521) (41134517178198439669195625315838025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082P00LogArgument = N3.frac (187985437540134969443418918118409630717521) (41134517178198439669195625315838025000000) := rfl
  have hInt23 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187985437540134969443418918118409630717521 : Int) * 41134517178198439669195625315838025000000 = (187985437540134969443418918118409630717521 : Int) * 41134517178198439669195625315838025000000 := rfl
  have hBridge26 : ((q11EdgeS003G014082P00U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082P00AtanArgument_exact : q11EdgeS003G014082P00U / q11EdgeS003G014082Y = q11EdgeS003G014082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G014082P00U = N3.frac (430152851986527522039) (202816461802779805000) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (430152851986527522039 : Int) * 40563292360555961 * (54350358490000000000 : Int) = (430152851986527522039 : Int) * 202816461802779805000 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082P00U / q11EdgeS003G014082Y) = N3.frac (430152851986527522039) (54350358490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082P00AtanArgument = N3.frac (430152851986527522039) (54350358490000000000) := rfl
  have hInt10 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (430152851986527522039 : Int) * 54350358490000000000 = (430152851986527522039 : Int) * 54350358490000000000 := rfl
  have hBridge13 : (q11EdgeS003G014082P00U / q11EdgeS003G014082Y) = q11EdgeS003G014082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082P00LogK : Int := 2
def q11EdgeS003G014082P00LogDown : Rat := ((157024584071 : Rat) / 137438953472)
def q11EdgeS003G014082P00LogUp : Rat := ((1256196672569 : Rat) / 1099511627776)
def q11EdgeS003G014082P00LogY : Rat := ((19585630599 : Rat) / 294463537543)
theorem q11EdgeS003G014082P00LogK_exact : logRed q11EdgeS003G014082P00LogArgument = q11EdgeS003G014082P00LogK := by
  have hBridge1 : q11EdgeS003G014082P00LogArgument = N3.frac (187985437540134969443418918118409630717521) (41134517178198439669195625315838025000000) := rfl
  have hInt2 : (41134517178198439669195625315838025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (19962240989492805818520125086537334184881 : Int) * 187985437540134969443418918118409630717521 + (-91227778131800458954169843024418192111268 : Int) * 41134517178198439669195625315838025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082P00LogArgument.num = (187985437540134969443418918118409630717521 : Int) ∧ q11EdgeS003G014082P00LogArgument.den = (41134517178198439669195625315838025000000 : Nat) := N3.canonical hInt2 (19962240989492805818520125086537334184881) (-91227778131800458954169843024418192111268) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 187985437540134969443418918118409630717521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (187985437540134969443418918118409630717521 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 187985437540134969443418918118409630717521 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (187985437540134969443418918118409630717521 : Int) * 1 * (329076137425587517353565002526704200000000 : Int) = (187985437540134969443418918118409630717521 : Int) * 41134517178198439669195625315838025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082P00LogArgument / pow2z (3 : Int)) = N3.frac (187985437540134969443418918118409630717521) (329076137425587517353565002526704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (187985437540134969443418918118409630717521 : Int) * 3 ≤ (4 : Int) * 329076137425587517353565002526704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 752348237081945161084003255751587907847437 rfl
  have hBridge42 : (q11EdgeS003G014082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (329076137425587517353565002526704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329076137425587517353565002526704199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (187985437540134969443418918118409630717521 : Int) * 3 < (2 : Int) * 329076137425587517353565002526704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94195962230770126376873250698179507847436 rfl
  have hBridge46 : (q11EdgeS003G014082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G014082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 187985437540134969443418918118409630717521 : Int) - (Nat.log2 41134517178198439669195625315838025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G014082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS003G014082P00LogDown_exact : rdn (q11EdgeS003G014082P00LogArgument / pow2z q11EdgeS003G014082P00LogK) = q11EdgeS003G014082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P00LogArgument = N3.frac (187985437540134969443418918118409630717521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (164538068712793758676782501263352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187985437540134969443418918118409630717521 : Int) * 1 * (164538068712793758676782501263352100000000 : Int) = (187985437540134969443418918118409630717521 : Int) * 41134517178198439669195625315838025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P00LogArgument / pow2z q11EdgeS003G014082P00LogK) = N3.frac (187985437540134969443418918118409630717521) (164538068712793758676782501263352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (164538068712793758676782501263352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1256196672568 : Int) * 164538068712793758676782501263352100000000 ≤ (187985437540134969443418918118409630717521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160911082461398707774267880781372753463296 rfl
  have hInt18 : (187985437540134969443418918118409630717521 : Int) * 1099511627776 < ((1256196672568 : Int)+1) * 164538068712793758676782501263352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3626986251395050902514620481979346536703 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082P00LogArgument / pow2z q11EdgeS003G014082P00LogK)) = N3.frac (1256196672568) 1099511627776 := root129_rdn_cert (1256196672568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P00LogDown = N3.frac (157024584071) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1256196672568 : Int) * 137438953472 = (157024584071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082P00LogArgument / pow2z q11EdgeS003G014082P00LogK)) = q11EdgeS003G014082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P00LogUp_exact : rup (q11EdgeS003G014082P00LogArgument / pow2z q11EdgeS003G014082P00LogK) = q11EdgeS003G014082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G014082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P00LogArgument = N3.frac (187985437540134969443418918118409630717521) (41134517178198439669195625315838025000000) := rfl
  have hInt10 : (41134517178198439669195625315838025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (164538068712793758676782501263352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187985437540134969443418918118409630717521 : Int) * 1 * (164538068712793758676782501263352100000000 : Int) = (187985437540134969443418918118409630717521 : Int) * 41134517178198439669195625315838025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P00LogArgument / pow2z q11EdgeS003G014082P00LogK) = N3.frac (187985437540134969443418918118409630717521) (164538068712793758676782501263352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (164538068712793758676782501263352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1256196672569 : Int)-1) * 164538068712793758676782501263352100000000 < (187985437540134969443418918118409630717521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160911082461398707774267880781372753463295 rfl
  have hInt18 : (187985437540134969443418918118409630717521 : Int) * 1099511627776 ≤ (1256196672569 : Int) * 164538068712793758676782501263352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3626986251395050902514620481979346536704 rfl
  have hBridge19 : (rup (q11EdgeS003G014082P00LogArgument / pow2z q11EdgeS003G014082P00LogK)) = N3.frac (1256196672569) 1099511627776 := root129_rup_cert (1256196672569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P00LogUp = N3.frac (1256196672569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1256196672569 : Int) * 1099511627776 = (1256196672569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082P00LogArgument / pow2z q11EdgeS003G014082P00LogK)) = q11EdgeS003G014082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P00LogY_exact : logCoordinate q11EdgeS003G014082P00LogDown = q11EdgeS003G014082P00LogY := by
  have hBridge1 : q11EdgeS003G014082P00LogDown = N3.frac (157024584071) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((157024584071 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (19585630599 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082P00LogDown - (1 : Rat)) = N3.frac (19585630599) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((157024584071 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (294463537543 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082P00LogDown + (1 : Rat)) = N3.frac (294463537543) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19585630599 : Int) * 137438953472 * (294463537543 : Int) = (19585630599 : Int) * 137438953472 * (294463537543 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082P00LogDown - (1 : Rat)) / (q11EdgeS003G014082P00LogDown + (1 : Rat))) = N3.frac (19585630599) (294463537543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082P00LogDown = ((q11EdgeS003G014082P00LogDown - (1 : Rat)) / (q11EdgeS003G014082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082P00LogDown = N3.frac (19585630599) (294463537543) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt23 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19585630599 : Int) * 294463537543 = (19585630599 : Int) * 294463537543 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082P00LogDown = q11EdgeS003G014082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082P00LogH0 : Rat := ((269972549319445667548647571926234015644330473022340724720766132231715818538085032982490169795351699799460598111593044 : Rat) / 269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695)
def q11EdgeS003G014082P00LogH1 : Rat := ((3117236785455741248238201194989061950345222706792782052756701271481347092921549827824878639447 : Rat) / 9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165)
def q11EdgeS003G014082P00LogH2 : Rat := ((7193773466844930918663279201383548428172876173369358602948767626607264 : Rat) / 35855174512146170892580753324266115916438662042922833559951996378342695)
def q11EdgeS003G014082P00LogH3 : Rat := ((11855446629955045134220909862962181099708781745 : Rat) / 82702528172010806750706598148836014809294656811)
def q11EdgeS003G014082P00LogH4 : Rat := ((957248896699359841134548 : Rat) / 8584168719291439277208051)
def q11EdgeS003G014082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P00LogP1 : Rat := ((383596925960485098801 : Rat) / 86708774942337770476849)
def q11EdgeS003G014082P00LogP2 : Rat := ((147146601606333886739301198868766731637601 : Rat) / 7518411652000982431882418013530546800844968801)
def q11EdgeS003G014082P00LogP3 : Rat := ((56444984041721857658585205047064452523649121646888049011616401 : Rat) / 651912263857203107137831878623020289389793855325869701090036297788049)
def q11EdgeS003G014082P00LogP4 : Rat := ((21652122364293142377255071265915873460386837379889291814173476292275434311197035201 : Rat) / 56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601)
def q11EdgeS003G014082P00LogP5 : Rat := ((8305687579463120102821675849005783508115003993754454440847503340855589763554477449715626660610759894001 : Rat) / 4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249)
def q11EdgeS003G014082P00LogP6 : Rat := ((3186036223470235177718952129519789467645343608779183924773453436030698558876833333613503013694346299722464958718238772192801 : Rat) / 424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401)
theorem q11EdgeS003G014082P00LogH6_exact : hsum (q11EdgeS003G014082P00LogY ^ 2) 6 0 = q11EdgeS003G014082P00LogH6 := by
  have hBridge1 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt2 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge6 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge8 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082P00LogH5_exact : hsum (q11EdgeS003G014082P00LogY ^ 2) 5 1 = q11EdgeS003G014082P00LogH5 := by
  have hBridge1 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt2 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge6 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge8 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (383596925960485098801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 86708774942337770476849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH6)) = q11EdgeS003G014082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 5 0 q11EdgeS003G014082P00LogH6 q11EdgeS003G014082P00LogH5 q11EdgeS003G014082P00LogH6_exact hBridge32
theorem q11EdgeS003G014082P00LogH4_exact : hsum (q11EdgeS003G014082P00LogY ^ 2) 4 2 = q11EdgeS003G014082P00LogH4 := by
  have hBridge1 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt2 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge6 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge8 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P00LogH4 = N3.frac (957248896699359841134548) (8584168719291439277208051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (953796524365715475245339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (383596925960485098801 : Int) * (1 : Int) * (953796524365715475245339 : Int) = (383596925960485098801 : Int) * 86708774942337770476849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH5) = N3.frac (383596925960485098801) (953796524365715475245339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (953796524365715475245339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8584168719291439277208051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 953796524365715475245339 + (383596925960485098801 : Int) * 9) * (8584168719291439277208051 : Int) = (957248896699359841134548 : Int) * 9 * 953796524365715475245339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH5)) = N3.frac (957248896699359841134548) (8584168719291439277208051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8584168719291439277208051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8584168719291439277208051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (957248896699359841134548 : Int) * 8584168719291439277208051 = (957248896699359841134548 : Int) * 8584168719291439277208051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH5)) = q11EdgeS003G014082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 4 1 q11EdgeS003G014082P00LogH5 q11EdgeS003G014082P00LogH4 q11EdgeS003G014082P00LogH5_exact hBridge32
theorem q11EdgeS003G014082P00LogH3_exact : hsum (q11EdgeS003G014082P00LogY ^ 2) 3 3 = q11EdgeS003G014082P00LogH3 := by
  have hBridge1 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt2 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge6 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge8 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P00LogH3 = N3.frac (11855446629955045134220909862962181099708781745) (82702528172010806750706598148836014809294656811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P00LogH4 = N3.frac (957248896699359841134548) (8584168719291439277208051) := rfl
  have hInt19 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8584168719291439277208051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82702528172010806750706598148836014809294656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (383596925960485098801 : Int) * (957248896699359841134548 : Int) * (82702528172010806750706598148836014809294656811 : Int) = (40799748239215598405681555985607555523830772 : Int) * 86708774942337770476849 * 8584168719291439277208051 := rfl
  have hBridge23 : ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH4) = N3.frac (40799748239215598405681555985607555523830772) (82702528172010806750706598148836014809294656811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82702528172010806750706598148836014809294656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82702528172010806750706598148836014809294656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82702528172010806750706598148836014809294656811 + (40799748239215598405681555985607555523830772 : Int) * 7) * (82702528172010806750706598148836014809294656811 : Int) = (11855446629955045134220909862962181099708781745 : Int) * 7 * 82702528172010806750706598148836014809294656811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH4)) = N3.frac (11855446629955045134220909862962181099708781745) (82702528172010806750706598148836014809294656811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82702528172010806750706598148836014809294656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82702528172010806750706598148836014809294656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11855446629955045134220909862962181099708781745 : Int) * 82702528172010806750706598148836014809294656811 = (11855446629955045134220909862962181099708781745 : Int) * 82702528172010806750706598148836014809294656811 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH4)) = q11EdgeS003G014082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 3 2 q11EdgeS003G014082P00LogH4 q11EdgeS003G014082P00LogH3 q11EdgeS003G014082P00LogH4_exact hBridge32
theorem q11EdgeS003G014082P00LogH2_exact : hsum (q11EdgeS003G014082P00LogY ^ 2) 2 4 = q11EdgeS003G014082P00LogH2 := by
  have hBridge1 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt2 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge6 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge8 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P00LogH2 = N3.frac (7193773466844930918663279201383548428172876173369358602948767626607264) (35855174512146170892580753324266115916438662042922833559951996378342695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P00LogH3 = N3.frac (11855446629955045134220909862962181099708781745) (82702528172010806750706598148836014809294656811) := rfl
  have hInt19 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82702528172010806750706598148836014809294656811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7171034902429234178516150664853223183287732408584566711990399275668539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (383596925960485098801 : Int) * (11855446629955045134220909862962181099708781745 : Int) * (7171034902429234178516150664853223183287732408584566711990399275668539 : Int) = (4547712883139348029425707306065048977028752956958378191673670187745 : Int) * 86708774942337770476849 * 82702528172010806750706598148836014809294656811 := rfl
  have hBridge23 : ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH3) = N3.frac (4547712883139348029425707306065048977028752956958378191673670187745) (7171034902429234178516150664853223183287732408584566711990399275668539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7171034902429234178516150664853223183287732408584566711990399275668539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35855174512146170892580753324266115916438662042922833559951996378342695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7171034902429234178516150664853223183287732408584566711990399275668539 + (4547712883139348029425707306065048977028752956958378191673670187745 : Int) * 5) * (35855174512146170892580753324266115916438662042922833559951996378342695 : Int) = (7193773466844930918663279201383548428172876173369358602948767626607264 : Int) * 5 * 7171034902429234178516150664853223183287732408584566711990399275668539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH3)) = N3.frac (7193773466844930918663279201383548428172876173369358602948767626607264) (35855174512146170892580753324266115916438662042922833559951996378342695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35855174512146170892580753324266115916438662042922833559951996378342695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35855174512146170892580753324266115916438662042922833559951996378342695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7193773466844930918663279201383548428172876173369358602948767626607264 : Int) * 35855174512146170892580753324266115916438662042922833559951996378342695 = (7193773466844930918663279201383548428172876173369358602948767626607264 : Int) * 35855174512146170892580753324266115916438662042922833559951996378342695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH3)) = q11EdgeS003G014082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 2 3 q11EdgeS003G014082P00LogH3 q11EdgeS003G014082P00LogH2 q11EdgeS003G014082P00LogH3_exact hBridge32
theorem q11EdgeS003G014082P00LogH1_exact : hsum (q11EdgeS003G014082P00LogY ^ 2) 1 5 = q11EdgeS003G014082P00LogH1 := by
  have hBridge1 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt2 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge6 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge8 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P00LogH1 = N3.frac (3117236785455741248238201194989061950345222706792782052756701271481347092921549827824878639447) (9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P00LogH2 = N3.frac (7193773466844930918663279201383548428172876173369358602948767626607264) (35855174512146170892580753324266115916438662042922833559951996378342695) := rfl
  have hInt19 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35855174512146170892580753324266115916438662042922833559951996378342695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3108958257291927796724327520639385437321541033123462514538899920290571069751011023106485768055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (383596925960485098801 : Int) * (7193773466844930918663279201383548428172876173369358602948767626607264 : Int) * (3108958257291927796724327520639385437321541033123462514538899920290571069751011023106485768055 : Int) = (2759509387937817171291224783225504341227224556439846072600450396925341056846268239464290464 : Int) * 86708774942337770476849 * 35855174512146170892580753324266115916438662042922833559951996378342695 := rfl
  have hBridge23 : ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH2) = N3.frac (2759509387937817171291224783225504341227224556439846072600450396925341056846268239464290464) (3108958257291927796724327520639385437321541033123462514538899920290571069751011023106485768055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3108958257291927796724327520639385437321541033123462514538899920290571069751011023106485768055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3108958257291927796724327520639385437321541033123462514538899920290571069751011023106485768055 + (2759509387937817171291224783225504341227224556439846072600450396925341056846268239464290464 : Int) * 3) * (9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165 : Int) = (3117236785455741248238201194989061950345222706792782052756701271481347092921549827824878639447 : Int) * 3 * 3108958257291927796724327520639385437321541033123462514538899920290571069751011023106485768055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH2)) = N3.frac (3117236785455741248238201194989061950345222706792782052756701271481347092921549827824878639447) (9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3117236785455741248238201194989061950345222706792782052756701271481347092921549827824878639447 : Int) * 9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165 = (3117236785455741248238201194989061950345222706792782052756701271481347092921549827824878639447 : Int) * 9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH2)) = q11EdgeS003G014082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 1 4 q11EdgeS003G014082P00LogH2 q11EdgeS003G014082P00LogH1 q11EdgeS003G014082P00LogH2_exact hBridge32
theorem q11EdgeS003G014082P00LogH0_exact : hsum (q11EdgeS003G014082P00LogY ^ 2) 0 6 = q11EdgeS003G014082P00LogH0 := by
  have hBridge1 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt2 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge6 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge8 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P00LogH0 = N3.frac (269972549319445667548647571926234015644330473022340724720766132231715818538085032982490169795351699799460598111593044) (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P00LogH1 = N3.frac (3117236785455741248238201194989061950345222706792782052756701271481347092921549827824878639447) (9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165) := rfl
  have hInt19 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (383596925960485098801 : Int) * (3117236785455741248238201194989061950345222706792782052756701271481347092921549827824878639447 : Int) * (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 : Int) = (398587482797255516094801639518629771579505184085842931741624101553171584951999922120410599570158666470028750334349 : Int) * 86708774942337770476849 * 9326874771875783390172982561918156311964623099370387543616699760871713209253033069319457304165 := rfl
  have hBridge23 : ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH1) = N3.frac (398587482797255516094801639518629771579505184085842931741624101553171584951999922120410599570158666470028750334349) (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 + (398587482797255516094801639518629771579505184085842931741624101553171584951999922120410599570158666470028750334349 : Int) * 1) * (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 : Int) = (269972549319445667548647571926234015644330473022340724720766132231715818538085032982490169795351699799460598111593044 : Int) * 1 * 269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH1)) = N3.frac (269972549319445667548647571926234015644330473022340724720766132231715818538085032982490169795351699799460598111593044) (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (269972549319445667548647571926234015644330473022340724720766132231715818538085032982490169795351699799460598111593044 : Int) * 269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 = (269972549319445667548647571926234015644330473022340724720766132231715818538085032982490169795351699799460598111593044 : Int) * 269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P00LogY ^ 2) * q11EdgeS003G014082P00LogH1)) = q11EdgeS003G014082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 0 5 q11EdgeS003G014082P00LogH1 q11EdgeS003G014082P00LogH0 q11EdgeS003G014082P00LogH1_exact hBridge32
theorem q11EdgeS003G014082P00LogP0_exact : (q11EdgeS003G014082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P00LogP0 := by
  have hBridge1 : q11EdgeS003G014082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082P00LogP1_exact : (q11EdgeS003G014082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P00LogP1 := by
  have hBridge1 : q11EdgeS003G014082P00LogP1 = N3.frac (383596925960485098801) (86708774942337770476849) := rfl
  have hBridge2 : q11EdgeS003G014082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt4 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge8 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge10 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (383596925960485098801 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 1 * 86708774942337770476849 := rfl
  have hBridge15 : (q11EdgeS003G014082P00LogP0 * (q11EdgeS003G014082P00LogY ^ 2)) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (383596925960485098801 : Int) * 86708774942337770476849 = (383596925960485098801 : Int) * 86708774942337770476849 := rfl
  have hBridge19 : (q11EdgeS003G014082P00LogP0 * (q11EdgeS003G014082P00LogY ^ 2)) = q11EdgeS003G014082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 0 q11EdgeS003G014082P00LogP0 q11EdgeS003G014082P00LogP1 q11EdgeS003G014082P00LogP0_exact hBridge19
theorem q11EdgeS003G014082P00LogP2_exact : (q11EdgeS003G014082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P00LogP2 := by
  have hBridge1 : q11EdgeS003G014082P00LogP2 = N3.frac (147146601606333886739301198868766731637601) (7518411652000982431882418013530546800844968801) := rfl
  have hBridge2 : q11EdgeS003G014082P00LogP1 = N3.frac (383596925960485098801) (86708774942337770476849) := rfl
  have hBridge3 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt4 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge8 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge10 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge9.trans hBridge8
  have hInt11 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7518411652000982431882418013530546800844968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383596925960485098801 : Int) * (383596925960485098801 : Int) * (7518411652000982431882418013530546800844968801 : Int) = (147146601606333886739301198868766731637601 : Int) * 86708774942337770476849 * 86708774942337770476849 := rfl
  have hBridge15 : (q11EdgeS003G014082P00LogP1 * (q11EdgeS003G014082P00LogY ^ 2)) = N3.frac (147146601606333886739301198868766731637601) (7518411652000982431882418013530546800844968801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7518411652000982431882418013530546800844968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7518411652000982431882418013530546800844968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147146601606333886739301198868766731637601 : Int) * 7518411652000982431882418013530546800844968801 = (147146601606333886739301198868766731637601 : Int) * 7518411652000982431882418013530546800844968801 := rfl
  have hBridge19 : (q11EdgeS003G014082P00LogP1 * (q11EdgeS003G014082P00LogY ^ 2)) = q11EdgeS003G014082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 1 q11EdgeS003G014082P00LogP1 q11EdgeS003G014082P00LogP2 q11EdgeS003G014082P00LogP1_exact hBridge19
theorem q11EdgeS003G014082P00LogP3_exact : (q11EdgeS003G014082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P00LogP3 := by
  have hBridge1 : q11EdgeS003G014082P00LogP3 = N3.frac (56444984041721857658585205047064452523649121646888049011616401) (651912263857203107137831878623020289389793855325869701090036297788049) := rfl
  have hBridge2 : q11EdgeS003G014082P00LogP2 = N3.frac (147146601606333886739301198868766731637601) (7518411652000982431882418013530546800844968801) := rfl
  have hBridge3 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt4 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge8 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge10 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge9.trans hBridge8
  have hInt11 : (7518411652000982431882418013530546800844968801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (651912263857203107137831878623020289389793855325869701090036297788049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147146601606333886739301198868766731637601 : Int) * (383596925960485098801 : Int) * (651912263857203107137831878623020289389793855325869701090036297788049 : Int) = (56444984041721857658585205047064452523649121646888049011616401 : Int) * 7518411652000982431882418013530546800844968801 * 86708774942337770476849 := rfl
  have hBridge15 : (q11EdgeS003G014082P00LogP2 * (q11EdgeS003G014082P00LogY ^ 2)) = N3.frac (56444984041721857658585205047064452523649121646888049011616401) (651912263857203107137831878623020289389793855325869701090036297788049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (651912263857203107137831878623020289389793855325869701090036297788049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (651912263857203107137831878623020289389793855325869701090036297788049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56444984041721857658585205047064452523649121646888049011616401 : Int) * 651912263857203107137831878623020289389793855325869701090036297788049 = (56444984041721857658585205047064452523649121646888049011616401 : Int) * 651912263857203107137831878623020289389793855325869701090036297788049 := rfl
  have hBridge19 : (q11EdgeS003G014082P00LogP2 * (q11EdgeS003G014082P00LogY ^ 2)) = q11EdgeS003G014082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 2 q11EdgeS003G014082P00LogP2 q11EdgeS003G014082P00LogP3 q11EdgeS003G014082P00LogP2_exact hBridge19
theorem q11EdgeS003G014082P00LogP4_exact : (q11EdgeS003G014082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P00LogP4 := by
  have hBridge1 : q11EdgeS003G014082P00LogP4 = N3.frac (21652122364293142377255071265915873460386837379889291814173476292275434311197035201) (56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601) := rfl
  have hBridge2 : q11EdgeS003G014082P00LogP3 = N3.frac (56444984041721857658585205047064452523649121646888049011616401) (651912263857203107137831878623020289389793855325869701090036297788049) := rfl
  have hBridge3 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt4 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge8 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge10 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge9.trans hBridge8
  have hInt11 : (651912263857203107137831878623020289389793855325869701090036297788049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56444984041721857658585205047064452523649121646888049011616401 : Int) * (383596925960485098801 : Int) * (56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601 : Int) = (21652122364293142377255071265915873460386837379889291814173476292275434311197035201 : Int) * 651912263857203107137831878623020289389793855325869701090036297788049 * 86708774942337770476849 := rfl
  have hBridge15 : (q11EdgeS003G014082P00LogP3 * (q11EdgeS003G014082P00LogY ^ 2)) = N3.frac (21652122364293142377255071265915873460386837379889291814173476292275434311197035201) (56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21652122364293142377255071265915873460386837379889291814173476292275434311197035201 : Int) * 56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601 = (21652122364293142377255071265915873460386837379889291814173476292275434311197035201 : Int) * 56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601 := rfl
  have hBridge19 : (q11EdgeS003G014082P00LogP3 * (q11EdgeS003G014082P00LogY ^ 2)) = q11EdgeS003G014082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 3 q11EdgeS003G014082P00LogP3 q11EdgeS003G014082P00LogP4 q11EdgeS003G014082P00LogP3_exact hBridge19
theorem q11EdgeS003G014082P00LogP5_exact : (q11EdgeS003G014082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P00LogP5 := by
  have hBridge1 : q11EdgeS003G014082P00LogP5 = N3.frac (8305687579463120102821675849005783508115003993754454440847503340855589763554477449715626660610759894001) (4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249) := rfl
  have hBridge2 : q11EdgeS003G014082P00LogP4 = N3.frac (21652122364293142377255071265915873460386837379889291814173476292275434311197035201) (56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601) := rfl
  have hBridge3 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt4 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge8 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge10 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge9.trans hBridge8
  have hInt11 : (56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21652122364293142377255071265915873460386837379889291814173476292275434311197035201 : Int) * (383596925960485098801 : Int) * (4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249 : Int) = (8305687579463120102821675849005783508115003993754454440847503340855589763554477449715626660610759894001 : Int) * 56526513768944141758624136738897917042209836965881136627979998550737655813654745874663377601 * 86708774942337770476849 := rfl
  have hBridge15 : (q11EdgeS003G014082P00LogP4 * (q11EdgeS003G014082P00LogY ^ 2)) = N3.frac (8305687579463120102821675849005783508115003993754454440847503340855589763554477449715626660610759894001) (4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8305687579463120102821675849005783508115003993754454440847503340855589763554477449715626660610759894001 : Int) * 4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249 = (8305687579463120102821675849005783508115003993754454440847503340855589763554477449715626660610759894001 : Int) * 4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249 := rfl
  have hBridge19 : (q11EdgeS003G014082P00LogP4 * (q11EdgeS003G014082P00LogY ^ 2)) = q11EdgeS003G014082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 4 q11EdgeS003G014082P00LogP4 q11EdgeS003G014082P00LogP5 q11EdgeS003G014082P00LogP4_exact hBridge19
theorem q11EdgeS003G014082P00LogP6_exact : (q11EdgeS003G014082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P00LogP6 := by
  have hBridge1 : q11EdgeS003G014082P00LogP6 = N3.frac (3186036223470235177718952129519789467645343608779183924773453436030698558876833333613503013694346299722464958718238772192801) (424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401) := rfl
  have hBridge2 : q11EdgeS003G014082P00LogP5 = N3.frac (8305687579463120102821675849005783508115003993754454440847503340855589763554477449715626660610759894001) (4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249) := rfl
  have hBridge3 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hInt4 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge8 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge10 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge9.trans hBridge8
  have hInt11 : (4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8305687579463120102821675849005783508115003993754454440847503340855589763554477449715626660610759894001 : Int) * (383596925960485098801 : Int) * (424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401 : Int) = (3186036223470235177718952129519789467645343608779183924773453436030698558876833333613503013694346299722464958718238772192801 : Int) * 4901344760666334764228232187031188834050017597059179668891354693275684490056964237461268349014209838781646715659249 * 86708774942337770476849 := rfl
  have hBridge15 : (q11EdgeS003G014082P00LogP5 * (q11EdgeS003G014082P00LogY ^ 2)) = N3.frac (3186036223470235177718952129519789467645343608779183924773453436030698558876833333613503013694346299722464958718238772192801) (424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3186036223470235177718952129519789467645343608779183924773453436030698558876833333613503013694346299722464958718238772192801 : Int) * 424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401 = (3186036223470235177718952129519789467645343608779183924773453436030698558876833333613503013694346299722464958718238772192801 : Int) * 424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401 := rfl
  have hBridge19 : (q11EdgeS003G014082P00LogP5 * (q11EdgeS003G014082P00LogY ^ 2)) = q11EdgeS003G014082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00LogY ^ 2) 5 q11EdgeS003G014082P00LogP5 q11EdgeS003G014082P00LogP6 q11EdgeS003G014082P00LogP5_exact hBridge19
def q11EdgeS003G014082P00LogPositive : QI := ⟨((1670726496719 : Rat) / 1099511627776), ((1670726496721 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P00LogPositive_exact : logPos q11EdgeS003G014082P00LogArgument q11EdgeS003G014082P00LogK = q11EdgeS003G014082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082P00LogArgument q11EdgeS003G014082P00LogK q11EdgeS003G014082P00LogDown q11EdgeS003G014082P00LogUp q11EdgeS003G014082P00LogY q11EdgeS003G014082P00LogH0 q11EdgeS003G014082P00LogP6 q11EdgeS003G014082P00LogPositive
    q11EdgeS003G014082P00LogDown_exact q11EdgeS003G014082P00LogUp_exact q11EdgeS003G014082P00LogY_exact q11EdgeS003G014082P00LogH0_exact q11EdgeS003G014082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P00LogDown = N3.frac (157024584071) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G014082P00LogUp = N3.frac (1256196672569) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082P00LogY = N3.frac (19585630599) (294463537543) := rfl
  have hBridge7 : q11EdgeS003G014082P00LogH0 = N3.frac (269972549319445667548647571926234015644330473022340724720766132231715818538085032982490169795351699799460598111593044) (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695) := rfl
  have hBridge8 : q11EdgeS003G014082P00LogP6 = N3.frac (3186036223470235177718952129519789467645343608779183924773453436030698558876833333613503013694346299722464958718238772192801) (424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (157024584071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157024584070 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (294463537543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294463537542 rfl
  have hInt15 : (0 : Int) * 294463537543 ≤ (19585630599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19585630599 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G014082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19585630599 : Int) * (269972549319445667548647571926234015644330473022340724720766132231715818538085032982490169795351699799460598111593044 : Int) * (79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385 : Int) = (5287582622840971692058773205785502307638243613294500508694872890160373493831849668845783700760545819558977654069258339201953356 : Int) * 294463537543 * 269573961836648412032552770286715385872750967838254881789024508130162646953133033060369759195781541132990569361258695 := rfl
  have hBridge21 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogH0) = N3.frac (5287582622840971692058773205785502307638243613294500508694872890160373493831849668845783700760545819558977654069258339201953356) (79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5287582622840971692058773205785502307638243613294500508694872890160373493831849668845783700760545819558977654069258339201953356 : Int) * (79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385 : Int) = (10575165245681943384117546411571004615276487226589001017389745780320746987663699337691567401521091639117955308138516678403906712 : Int) * 1 * 79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogH0)) = N3.frac (10575165245681943384117546411571004615276487226589001017389745780320746987663699337691567401521091639117955308138516678403906712) (79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (125143940966499284656954668003171627525619117492233461401234676476082560999388432314753270047248910070733379197479662229091045871183013612857324272743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19585630599 : Int) * (3186036223470235177718952129519789467645343608779183924773453436030698558876833333613503013694346299722464958718238772192801 : Int) * (125143940966499284656954668003171627525619117492233461401234676476082560999388432314753270047248910070733379197479662229091045871183013612857324272743 : Int) = (62400528547921040062458511850138999773552562263974669711291863759624538798083310011043799864590704921146734903177209116047513593117799 : Int) * 294463537543 * 424989599767423604584508032700102239719628177000656489736718073005570966015270670909795176926201660750294789164573512926076237250127226401 := rfl
  have hBridge31 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) = N3.frac (62400528547921040062458511850138999773552562263974669711291863759624538798083310011043799864590704921146734903177209116047513593117799) (125143940966499284656954668003171627525619117492233461401234676476082560999388432314753270047248910070733379197479662229091045871183013612857324272743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (294463537543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (19585630599 : Int) * (19585630599 : Int) * (86708774942337770476849 : Int) = (383596925960485098801 : Int) * 294463537543 * 294463537543 := rfl
  have hBridge36 : (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) = N3.frac (383596925960485098801) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G014082P00LogY ^ 2) = (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogY) := pow_two q11EdgeS003G014082P00LogY
  have hBridge38 : (q11EdgeS003G014082P00LogY ^ 2) = N3.frac (383596925960485098801) (86708774942337770476849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 86708774942337770476849 - (383596925960485098801 : Int) * 1) * (86708774942337770476849 : Int) = (86325178016377285378048 : Int) * 1 * 86708774942337770476849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2)) = N3.frac (86325178016377285378048) (86708774942337770476849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (125143940966499284656954668003171627525619117492233461401234676476082560999388432314753270047248910070733379197479662229091045871183013612857324272743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86708774942337770476849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (124590308060380460445485242691526907736557712501026101495263833818435178097245113371815841227811581104913503430863918726753258187925203212917524135936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (86325178016377285378048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (62400528547921040062458511850138999773552562263974669711291863759624538798083310011043799864590704921146734903177209116047513593117799 : Int) * 86708774942337770476849 * (124590308060380460445485242691526907736557712501026101495263833818435178097245113371815841227811581104913503430863918726753258187925203212917524135936 : Int) = (62400528547921040062458511850138999773552562263974669711291863759624538798083310011043799864590704921146734903177209116047513593117799 : Int) * 125143940966499284656954668003171627525619117492233461401234676476082560999388432314753270047248910070733379197479662229091045871183013612857324272743 * (86325178016377285378048 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) / ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2))) = N3.frac (62400528547921040062458511850138999773552562263974669711291863759624538798083310011043799864590704921146734903177209116047513593117799) (124590308060380460445485242691526907736557712501026101495263833818435178097245113371815841227811581104913503430863918726753258187925203212917524135936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (124590308060380460445485242691526907736557712501026101495263833818435178097245113371815841227811581104913503430863918726753258187925203212917524135936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (62295154030190230222742621345763453868278856250513050747631916909217589048622556685907920613905790552456751715431959363376629093962601606458762067968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (62400528547921040062458511850138999773552562263974669711291863759624538798083310011043799864590704921146734903177209116047513593117799 : Int) * (62295154030190230222742621345763453868278856250513050747631916909217589048622556685907920613905790552456751715431959363376629093962601606458762067968 : Int) = (62400528547921040062458511850138999773552562263974669711291863759624538798083310011043799864590704921146734903177209116047513593117799 : Int) * 1 * 124590308060380460445485242691526907736557712501026101495263833818435178097245113371815841227811581104913503430863918726753258187925203212917524135936 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) / ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2)))) = N3.frac (62400528547921040062458511850138999773552562263974669711291863759624538798083310011043799864590704921146734903177209116047513593117799) (62295154030190230222742621345763453868278856250513050747631916909217589048622556685907920613905790552456751715431959363376629093962601606458762067968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G014082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G014082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G014082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G014082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1256196672569 : Int) * 137438953472 - (157024584071 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G014082P00LogUp - q11EdgeS003G014082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1256196672568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (157024584071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1256196672568 : Int) = (1 : Int) * 1099511627776 * (157024584071 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G014082P00LogUp - q11EdgeS003G014082P00LogDown) / q11EdgeS003G014082P00LogDown) = N3.frac (1) (1256196672568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (62295154030190230222742621345763453868278856250513050747631916909217589048622556685907920613905790552456751715431959363376629093962601606458762067968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((10575165245681943384117546411571004615276487226589001017389745780320746987663699337691567401521091639117955308138516678403906712 : Int) * 62295154030190230222742621345763453868278856250513050747631916909217589048622556685907920613905790552456751715431959363376629093962601606458762067968 - (62400528547921040062458511850138999773552562263974669711291863759624538798083310011043799864590704921146734903177209116047513593117799 : Int) * 79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385) * (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 : Int) = (456451511193046564555138786271423113089078294941170146395627476605934809021018984176998260635588370165113087144379264731129364383208024673290900850143 : Int) * 79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385 * 62295154030190230222742621345763453868278856250513050747631916909217589048622556685907920613905790552456751715431959363376629093962601606458762067968 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) / ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2))))) = N3.frac (456451511193046564555138786271423113089078294941170146395627476605934809021018984176998260635588370165113087144379264731129364383208024673290900850143) (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G014082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((456451511193046564555138786271423113089078294941170146395627476605934809021018984176998260635588370165113087144379264731129364383208024673290900850143 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240) * (326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000 : Int) = (496503796847932101351897115927589784241886390778040469242493241028852456229584728405481382256677474216125296396909051924318631869764064942638134470415633718901033391 : Int) * 3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) / ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2))))) + ((q11EdgeS003G014082P00LogK : Rat) * L2.lo)) = N3.frac (496503796847932101351897115927589784241886390778040469242493241028852456229584728405481382256677474216125296396909051924318631869764064942638134470415633718901033391) (326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (62295154030190230222742621345763453868278856250513050747631916909217589048622556685907920613905790552456751715431959363376629093962601606458762067968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((10575165245681943384117546411571004615276487226589001017389745780320746987663699337691567401521091639117955308138516678403906712 : Int) * 62295154030190230222742621345763453868278856250513050747631916909217589048622556685907920613905790552456751715431959363376629093962601606458762067968 + (62400528547921040062458511850138999773552562263974669711291863759624538798083310011043799864590704921146734903177209116047513593117799 : Int) * 79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385) * (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 : Int) = (456451511193053428613279057585829983525381810231145237177476513819603051126032542876266049799689584983098192121920590871968713876210789899786143808033 : Int) * 79379702431901168909838935611450870902096536438729551935285445255133257321780143442045650772408887324640767276973945264867686385 * 62295154030190230222742621345763453868278856250513050747631916909217589048622556685907920613905790552456751715431959363376629093962601606458762067968 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) / ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2))))) = N3.frac (456451511193053428613279057585829983525381810231145237177476513819603051126032542876266049799689584983098192121920590871968713876210789899786143808033) (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1256196672568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((456451511193053428613279057585829983525381810231145237177476513819603051126032542876266049799689584983098192121920590871968713876210789899786143808033 : Int) * 1256196672568 + (1 : Int) * 3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240) * (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 : Int) = (456451511195780894420568875086405425134010860260227018312190239686409327092397308606818035916375784514350458603513239115192314426264396066112219527713 : Int) * 3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 * 1256196672568 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) / ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2))))) + ((q11EdgeS003G014082P00LogUp - q11EdgeS003G014082P00LogDown) / q11EdgeS003G014082P00LogDown)) = N3.frac (456451511195780894420568875086405425134010860260227018312190239686409327092397308606818035916375784514350458603513239115192314426264396066112219527713) (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G014082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((456451511195780894420568875086405425134010860260227018312190239686409327092397308606818035916375784514350458603513239115192314426264396066112219527713 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240) * (326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000 : Int) = (496503796848192867369074941450804433191455544913467071781753479415772522457842654897202889336387089502445719783164660611226704601903069356509207990876323852635780689 : Int) * 3426233471660462662250844174016989962755337093778217791119755430006967397674240617724935633764818480385121344348757764985714600167943088355231913738240 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) / ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2))))) + ((q11EdgeS003G014082P00LogUp - q11EdgeS003G014082P00LogDown) / q11EdgeS003G014082P00LogDown)) + ((q11EdgeS003G014082P00LogK : Rat) * L2.hi)) = N3.frac (496503796848192867369074941450804433191455544913467071781753479415772522457842654897202889336387089502445719783164660611226704601903069356509207990876323852635780689) (326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1670726496719 : Int) * 326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000 ≤ (496503796847932101351897115927589784241886390778040469242493241028852456229584728405481382256677474216125296396909051924318631869764064942638134470415633718901033391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61006654443628598829041672715558879692171650160259576306638947822592370749807841347567953360441829865074851946217952608798965313883268190220889547467641586939068416 rfl
  have hInt114 : (496503796847932101351897115927589784241886390778040469242493241028852456229584728405481382256677474216125296396909051924318631869764064942638134470415633718901033391 : Int) * 1099511627776 < ((1670726496719 : Int)+1) * 326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265744431949771847323725906746205452388224724902512963892617513321565744415353350375772618402102657171164900284307804702613330997299048433012134452532358413060931583 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) / ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2))))) + ((q11EdgeS003G014082P00LogK : Rat) * L2.lo))) = N3.frac (1670726496719) 1099511627776 := root129_rdn_cert (1670726496719 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1670726496721 : Int)-1) * 326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000 < (496503796848192867369074941450804433191455544913467071781753479415772522457842654897202889336387089502445719783164660611226704601903069356509207990876323852635780689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20970836066083471358131636042983744934120981212886691783665012508031781271913887303654666458798365764237392667673185486543042398133791449292115910502773422936817663 rfl
  have hInt118 : (496503796848192867369074941450804433191455544913467071781753479415772522457842654897202889336387089502445719783164660611226704601903069356509207990876323852635780689 : Int) * 1099511627776 ≤ (1670726496721 : Int) * 326751086393400446152767579461764332080396375062772540199256461144158115165161191723340571762544487036239752230525757311412296311182316623233024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305780250327316974794635943418780587146275393849885848415591448636126333893247304419685905303746121272002359562852571824869253913048525173940908089497226577063182336 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) / ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2))))) + ((q11EdgeS003G014082P00LogUp - q11EdgeS003G014082P00LogDown) / q11EdgeS003G014082P00LogDown)) + ((q11EdgeS003G014082P00LogK : Rat) * L2.hi))) = N3.frac (1670726496721) 1099511627776 := root129_rup_cert (1670726496721 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G014082P00LogPositive.lo = N3.frac (1670726496719) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G014082P00LogPositive.hi = N3.frac (1670726496721) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1670726496719 : Int) * 1099511627776 = (1670726496719 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) / ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2))))) + ((q11EdgeS003G014082P00LogK : Rat) * L2.lo))) = q11EdgeS003G014082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1670726496721 : Int) * 1099511627776 = (1670726496721 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G014082P00LogY * q11EdgeS003G014082P00LogP6) / ((1 : Rat) - (q11EdgeS003G014082P00LogY ^ 2))))) + ((q11EdgeS003G014082P00LogUp - q11EdgeS003G014082P00LogDown) / q11EdgeS003G014082P00LogDown)) + ((q11EdgeS003G014082P00LogK : Rat) * L2.hi))) = q11EdgeS003G014082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G014082P00LogValue : QI := ⟨((1670726496719 : Rat) / 1099511627776), ((1670726496721 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P00LogValue_exact : logI q11EdgeS003G014082P00LogArgument = q11EdgeS003G014082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082P00LogArgument q11EdgeS003G014082P00LogK q11EdgeS003G014082P00LogPositive q11EdgeS003G014082P00LogValue q11EdgeS003G014082P00LogK_exact q11EdgeS003G014082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P00LogArgument = N3.frac (187985437540134969443418918118409630717521) (41134517178198439669195625315838025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (41134517178198439669195625315838025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41134517178198439669195625315838024999999 rfl
  have hInt7 : (0 : Int) * 41134517178198439669195625315838025000000 < (187985437540134969443418918118409630717521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187985437540134969443418918118409630717520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P00LogPositive.lo = N3.frac (1670726496719) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G014082P00LogPositive.hi = N3.frac (1670726496721) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G014082P00LogValue.lo = N3.frac (1670726496719) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G014082P00LogValue.hi = N3.frac (1670726496721) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1670726496719 : Int) * 1099511627776 = (1670726496719 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G014082P00LogPositive.lo = q11EdgeS003G014082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1670726496721 : Int) * 1099511627776 = (1670726496721 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G014082P00LogPositive.hi = q11EdgeS003G014082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082P00AtanMagnitude : Rat := ((430152851986527522039 : Rat) / 54350358490000000000)
def q11EdgeS003G014082P00AtanReduced : Rat := ((54350358490000000000 : Rat) / 430152851986527522039)
def q11EdgeS003G014082P00AtanRatio : Rat := ((-212751418026527522039 : Rat) / 1774961766436110088156)
def q11EdgeS003G014082P00AtanDown : Rat := ((-131790251695 : Rat) / 1099511627776)
def q11EdgeS003G014082P00AtanUp : Rat := ((-65895125847 : Rat) / 549755813888)
def q11EdgeS003G014082P00AtanIndex : Nat := 1
theorem q11EdgeS003G014082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082P00AtanArgument = q11EdgeS003G014082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082P00AtanArgument = N3.frac (430152851986527522039) (54350358490000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (0 : Int) * 54350358490000000000 ≤ (430152851986527522039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430152851986527522039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082P00AtanMagnitude = N3.frac (430152851986527522039) (54350358490000000000) := rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (430152851986527522039 : Int) * 54350358490000000000 = (430152851986527522039 : Int) * 54350358490000000000 := rfl
  have hBridge11 : q11EdgeS003G014082P00AtanArgument = q11EdgeS003G014082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082P00AtanMagnitude = q11EdgeS003G014082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G014082P00AtanMagnitude = N3.frac (430152851986527522039) (54350358490000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt5 : (1 : Int) * 54350358490000000000 < (430152851986527522039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375802493496527522038 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54350358490000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (430152851986527522039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (430152851986527522039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54350358490000000000 * (430152851986527522039 : Int) = (54350358490000000000 : Int) * 1 * (430152851986527522039 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082P00AtanMagnitude) = N3.frac (54350358490000000000) (430152851986527522039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082P00AtanReduced = N3.frac (54350358490000000000) (430152851986527522039) := rfl
  have hInt14 : (430152851986527522039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (430152851986527522039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54350358490000000000 : Int) * 430152851986527522039 = (54350358490000000000 : Int) * 430152851986527522039 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082P00AtanMagnitude) = q11EdgeS003G014082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082P00AtanIndex_exact : atIdx q11EdgeS003G014082P00AtanReduced = q11EdgeS003G014082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G014082P00AtanReduced = N3.frac (54350358490000000000) (430152851986527522039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (430152851986527522039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430152851986527522038 rfl
  have hInt12 : (1 : Int) * 430152851986527522039 ≤ (54350358490000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4650015933472477961 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (430152851986527522039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430152851986527522038 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (54350358490000000000 : Int) * 8 < (3 : Int) * 430152851986527522039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 855655688039582566116 rfl
  have hBridge25 : q11EdgeS003G014082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G014082P00AtanIndex]
theorem q11EdgeS003G014082P00AtanRatio_exact : (q11EdgeS003G014082P00AtanReduced - (q11EdgeS003G014082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082P00AtanReduced * ((q11EdgeS003G014082P00AtanIndex : Rat) / 4)) = q11EdgeS003G014082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G014082P00AtanReduced = N3.frac (54350358490000000000) (430152851986527522039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G014082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G014082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (430152851986527522039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1720611407946110088156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54350358490000000000 : Int) * 4 - (1 : Int) * 430152851986527522039) * (1720611407946110088156 : Int) = (-212751418026527522039 : Int) * 430152851986527522039 * 4 := rfl
  have hBridge16 : (q11EdgeS003G014082P00AtanReduced - ((q11EdgeS003G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-212751418026527522039) (1720611407946110088156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (430152851986527522039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (430152851986527522039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54350358490000000000 : Int) * (1 : Int) * (430152851986527522039 : Int) = (13587589622500000000 : Int) * 430152851986527522039 * 4 := rfl
  have hBridge22 : (q11EdgeS003G014082P00AtanReduced * ((q11EdgeS003G014082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (13587589622500000000) (430152851986527522039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (430152851986527522039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (430152851986527522039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 430152851986527522039 + (13587589622500000000 : Int) * 1) * (430152851986527522039 : Int) = (443740441609027522039 : Int) * 1 * 430152851986527522039 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082P00AtanReduced * ((q11EdgeS003G014082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (443740441609027522039) (430152851986527522039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1720611407946110088156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (430152851986527522039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1774961766436110088156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (443740441609027522039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-212751418026527522039 : Int) * 430152851986527522039 * (1774961766436110088156 : Int) = (-212751418026527522039 : Int) * 1720611407946110088156 * (443740441609027522039 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082P00AtanReduced - ((q11EdgeS003G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P00AtanReduced * ((q11EdgeS003G014082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-212751418026527522039) (1774961766436110088156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082P00AtanRatio = N3.frac (-212751418026527522039) (1774961766436110088156) := rfl
  have hInt35 : (1774961766436110088156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1774961766436110088156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-212751418026527522039 : Int) * 1774961766436110088156 = (-212751418026527522039 : Int) * 1774961766436110088156 := rfl
  have hBridge38 : ((q11EdgeS003G014082P00AtanReduced - ((q11EdgeS003G014082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P00AtanReduced * ((q11EdgeS003G014082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082P00AtanDown_exact : rdn q11EdgeS003G014082P00AtanRatio = q11EdgeS003G014082P00AtanDown := by
  have hBridge1 : q11EdgeS003G014082P00AtanRatio = N3.frac (-212751418026527522039) (1774961766436110088156) := rfl
  have hInt2 : 0 < (1774961766436110088156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-131790251695 : Int) * 1774961766436110088156 ≤ (-212751418026527522039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1617246348843273869156 rfl
  have hInt4 : (-212751418026527522039 : Int) * 1099511627776 < ((-131790251695 : Int)+1) * 1774961766436110088156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157715417592836218999 rfl
  have hBridge5 : (rdn q11EdgeS003G014082P00AtanRatio) = N3.frac (-131790251695) 1099511627776 := root129_rdn_cert (-131790251695 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131790251695 : Int) * 1099511627776 = (-131790251695 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082P00AtanRatio) = q11EdgeS003G014082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082P00AtanUp_exact : rup q11EdgeS003G014082P00AtanRatio = q11EdgeS003G014082P00AtanUp := by
  have hBridge1 : q11EdgeS003G014082P00AtanRatio = N3.frac (-212751418026527522039) (1774961766436110088156) := rfl
  have hInt2 : 0 < (1774961766436110088156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-131790251694 : Int)-1) * 1774961766436110088156 < (-212751418026527522039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1617246348843273869155 rfl
  have hInt4 : (-212751418026527522039 : Int) * 1099511627776 ≤ (-131790251694 : Int) * 1774961766436110088156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157715417592836219000 rfl
  have hBridge5 : (rup q11EdgeS003G014082P00AtanRatio) = N3.frac (-131790251694) 1099511627776 := root129_rup_cert (-131790251694 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P00AtanUp = N3.frac (-65895125847) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131790251694 : Int) * 549755813888 = (-65895125847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082P00AtanRatio) = q11EdgeS003G014082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082P00AtanH0 : Rat := ((1781002362525346789361692942087413550597140118961230782946344532534272894008380004107485829459579011069585678762117767821793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G014082P00AtanH1 : Rat := ((489202844704612435345390232415643075410565191892441343344695827186720043231741140190312916423481791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G014082P00AtanH2 : Rat := ((1211998525511159004272393023218797025099998993470226677916962647634946969893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G014082P00AtanH3 : Rat := ((143090864921161081563483140691311753938263333459199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G014082P00AtanH4 : Rat := ((13141865981784437868410711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G014082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P00AtanP1 : Rat := ((17368670441831450373025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G014082P00AtanP2 : Rat := ((301670712916949509515926792230853411647650625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G014082P00AtanP3 : Rat := ((5239619194606842060604241250472080217667489258561208617021124390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G014082P00AtanP4 : Rat := ((91005219031820567648237224505813953016984270206184427435135190255449633254515082062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G014082P00AtanP5 : Rat := ((1580639657850378855039007807346005725710507147409333835810631459681628482201184678222983711200194521666025390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G014082P00AtanP6 : Rat := ((27453609304492452253305244674078547749908563010213513322420681187468487519964501185099273165352713622716729881595694271129277587890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G014082P00AtanH6_exact : hsum (-q11EdgeS003G014082P00AtanDown ^ 2) 6 0 = q11EdgeS003G014082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge8 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (-17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082P00AtanH5_exact : hsum (-q11EdgeS003G014082P00AtanDown ^ 2) 5 1 = q11EdgeS003G014082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge8 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (-17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17368670441831450373025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH6)) = q11EdgeS003G014082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P00AtanDown ^ 2) 5 0 q11EdgeS003G014082P00AtanH6 q11EdgeS003G014082P00AtanH5 q11EdgeS003G014082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_50cec4273bd8f304 : q11EdgeS003G014082P00AtanH4 = N3.frac (13141865981784437868410711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanH4_exact : hsum (-q11EdgeS003G014082P00AtanDown ^ 2) 4 2 = q11EdgeS003G014082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge8 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (-17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P00AtanH4 = N3.frac (13141865981784437868410711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50cec4273bd8f304
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17368670441831450373025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17368670441831450373025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH5) = N3.frac (-17368670441831450373025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17368670441831450373025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13141865981784437868410711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH5)) = N3.frac (13141865981784437868410711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13141865981784437868410711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13141865981784437868410711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH5)) = q11EdgeS003G014082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P00AtanDown ^ 2) 4 1 q11EdgeS003G014082P00AtanH5 q11EdgeS003G014082P00AtanH4 q11EdgeS003G014082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be76c0f37ad279fc : q11EdgeS003G014082P00AtanH3 = N3.frac (143090864921161081563483140691311753938263333459199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanH3_exact : hsum (-q11EdgeS003G014082P00AtanDown ^ 2) 3 3 = q11EdgeS003G014082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge8 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (-17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P00AtanH3 = N3.frac (143090864921161081563483140691311753938263333459199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be76c0f37ad279fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P00AtanH4 = N3.frac (13141865981784437868410711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50cec4273bd8f304
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17368670441831450373025 : Int) * (13141865981784437868410711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-228256739228329619811665392514323572524855470775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH4) = N3.frac (-228256739228329619811665392514323572524855470775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-228256739228329619811665392514323572524855470775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143090864921161081563483140691311753938263333459199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH4)) = N3.frac (143090864921161081563483140691311753938263333459199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143090864921161081563483140691311753938263333459199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143090864921161081563483140691311753938263333459199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH4)) = q11EdgeS003G014082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P00AtanDown ^ 2) 3 2 q11EdgeS003G014082P00AtanH4 q11EdgeS003G014082P00AtanH3 q11EdgeS003G014082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e5a1e72c850a3e44 : q11EdgeS003G014082P00AtanH2 = N3.frac (1211998525511159004272393023218797025099998993470226677916962647634946969893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanH2_exact : hsum (-q11EdgeS003G014082P00AtanDown ^ 2) 2 4 = q11EdgeS003G014082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge8 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (-17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P00AtanH2 = N3.frac (1211998525511159004272393023218797025099998993470226677916962647634946969893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5a1e72c850a3e44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P00AtanH3 = N3.frac (143090864921161081563483140691311753938263333459199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be76c0f37ad279fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17368670441831450373025 : Int) * (143090864921161081563483140691311753938263333459199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2485298076052267225766428959209101273689469412915452012262089972167706975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH3) = N3.frac (-2485298076052267225766428959209101273689469412915452012262089972167706975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2485298076052267225766428959209101273689469412915452012262089972167706975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211998525511159004272393023218797025099998993470226677916962647634946969893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH3)) = N3.frac (1211998525511159004272393023218797025099998993470226677916962647634946969893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211998525511159004272393023218797025099998993470226677916962647634946969893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211998525511159004272393023218797025099998993470226677916962647634946969893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH3)) = q11EdgeS003G014082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P00AtanDown ^ 2) 2 3 q11EdgeS003G014082P00AtanH3 q11EdgeS003G014082P00AtanH2 q11EdgeS003G014082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6063068c5939b2aa : q11EdgeS003G014082P00AtanH1 = N3.frac (489202844704612435345390232415643075410565191892441343344695827186720043231741140190312916423481791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanH1_exact : hsum (-q11EdgeS003G014082P00AtanDown ^ 2) 1 5 = q11EdgeS003G014082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge8 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (-17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P00AtanH1 = N3.frac (489202844704612435345390232415643075410565191892441343344695827186720043231741140190312916423481791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6063068c5939b2aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P00AtanH2 = N3.frac (1211998525511159004272393023218797025099998993470226677916962647634946969893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5a1e72c850a3e44
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17368670441831450373025 : Int) * (1211998525511159004272393023218797025099998993470226677916962647634946969893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-4210160593117793687859781709523463062659552771945446513070784220212713423586826864991325658867265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH2) = N3.frac (-4210160593117793687859781709523463062659552771945446513070784220212713423586826864991325658867265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-4210160593117793687859781709523463062659552771945446513070784220212713423586826864991325658867265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489202844704612435345390232415643075410565191892441343344695827186720043231741140190312916423481791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH2)) = N3.frac (489202844704612435345390232415643075410565191892441343344695827186720043231741140190312916423481791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489202844704612435345390232415643075410565191892441343344695827186720043231741140190312916423481791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489202844704612435345390232415643075410565191892441343344695827186720043231741140190312916423481791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH2)) = q11EdgeS003G014082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P00AtanDown ^ 2) 1 4 q11EdgeS003G014082P00AtanH2 q11EdgeS003G014082P00AtanH1 q11EdgeS003G014082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_efbef348fdfce10d : q11EdgeS003G014082P00AtanH0 = N3.frac (1781002362525346789361692942087413550597140118961230782946344532534272894008380004107485829459579011069585678762117767821793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanH0_exact : hsum (-q11EdgeS003G014082P00AtanDown ^ 2) 0 6 = q11EdgeS003G014082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge8 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (-17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P00AtanH0 = N3.frac (1781002362525346789361692942087413550597140118961230782946344532534272894008380004107485829459579011069585678762117767821793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efbef348fdfce10d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P00AtanH1 = N3.frac (489202844704612435345390232415643075410565191892441343344695827186720043231741140190312916423481791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6063068c5939b2aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17368670441831450373025 : Int) * (489202844704612435345390232415643075410565191892441343344695827186720043231741140190312916423481791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-8496802988880863269859044110673678313345995469421111445302401548395908049290943770858400363556506115495219414996245087775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH1) = N3.frac (-8496802988880863269859044110673678313345995469421111445302401548395908049290943770858400363556506115495219414996245087775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-8496802988880863269859044110673678313345995469421111445302401548395908049290943770858400363556506115495219414996245087775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1781002362525346789361692942087413550597140118961230782946344532534272894008380004107485829459579011069585678762117767821793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH1)) = N3.frac (1781002362525346789361692942087413550597140118961230782946344532534272894008380004107485829459579011069585678762117767821793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1781002362525346789361692942087413550597140118961230782946344532534272894008380004107485829459579011069585678762117767821793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1781002362525346789361692942087413550597140118961230782946344532534272894008380004107485829459579011069585678762117767821793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P00AtanDown ^ 2)) * q11EdgeS003G014082P00AtanH1)) = q11EdgeS003G014082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P00AtanDown ^ 2) 0 5 q11EdgeS003G014082P00AtanH1 q11EdgeS003G014082P00AtanH0 q11EdgeS003G014082P00AtanH1_exact hBridge33
theorem q11EdgeS003G014082P00AtanP0_exact : (q11EdgeS003G014082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G014082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7759f5ea4baefa55 : q11EdgeS003G014082P00AtanP1 = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanP1_exact : (q11EdgeS003G014082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G014082P00AtanP1 = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7759f5ea4baefa55
  have hBridge2 : q11EdgeS003G014082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge10 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17368670441831450373025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P00AtanP0 * (q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17368670441831450373025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17368670441831450373025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P00AtanP0 * (q11EdgeS003G014082P00AtanDown ^ 2)) = q11EdgeS003G014082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00AtanDown ^ 2) 0 q11EdgeS003G014082P00AtanP0 q11EdgeS003G014082P00AtanP1 q11EdgeS003G014082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_444551839ffa29b9 : q11EdgeS003G014082P00AtanP2 = N3.frac (301670712916949509515926792230853411647650625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanP2_exact : (q11EdgeS003G014082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G014082P00AtanP2 = N3.frac (301670712916949509515926792230853411647650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_444551839ffa29b9
  have hBridge2 : q11EdgeS003G014082P00AtanP1 = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7759f5ea4baefa55
  have hBridge3 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge10 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17368670441831450373025 : Int) * (17368670441831450373025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (301670712916949509515926792230853411647650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P00AtanP1 * (q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (301670712916949509515926792230853411647650625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301670712916949509515926792230853411647650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (301670712916949509515926792230853411647650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P00AtanP1 * (q11EdgeS003G014082P00AtanDown ^ 2)) = q11EdgeS003G014082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00AtanDown ^ 2) 1 q11EdgeS003G014082P00AtanP1 q11EdgeS003G014082P00AtanP2 q11EdgeS003G014082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6ec13c2735192c1 : q11EdgeS003G014082P00AtanP3 = N3.frac (5239619194606842060604241250472080217667489258561208617021124390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanP3_exact : (q11EdgeS003G014082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G014082P00AtanP3 = N3.frac (5239619194606842060604241250472080217667489258561208617021124390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6ec13c2735192c1
  have hBridge2 : q11EdgeS003G014082P00AtanP2 = N3.frac (301670712916949509515926792230853411647650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_444551839ffa29b9
  have hBridge3 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge10 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301670712916949509515926792230853411647650625 : Int) * (17368670441831450373025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5239619194606842060604241250472080217667489258561208617021124390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P00AtanP2 * (q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (5239619194606842060604241250472080217667489258561208617021124390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5239619194606842060604241250472080217667489258561208617021124390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5239619194606842060604241250472080217667489258561208617021124390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P00AtanP2 * (q11EdgeS003G014082P00AtanDown ^ 2)) = q11EdgeS003G014082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00AtanDown ^ 2) 2 q11EdgeS003G014082P00AtanP2 q11EdgeS003G014082P00AtanP3 q11EdgeS003G014082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a47031854e7d107a : q11EdgeS003G014082P00AtanP4 = N3.frac (91005219031820567648237224505813953016984270206184427435135190255449633254515082062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanP4_exact : (q11EdgeS003G014082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G014082P00AtanP4 = N3.frac (91005219031820567648237224505813953016984270206184427435135190255449633254515082062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a47031854e7d107a
  have hBridge2 : q11EdgeS003G014082P00AtanP3 = N3.frac (5239619194606842060604241250472080217667489258561208617021124390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6ec13c2735192c1
  have hBridge3 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge10 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5239619194606842060604241250472080217667489258561208617021124390625 : Int) * (17368670441831450373025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (91005219031820567648237224505813953016984270206184427435135190255449633254515082062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P00AtanP3 * (q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (91005219031820567648237224505813953016984270206184427435135190255449633254515082062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91005219031820567648237224505813953016984270206184427435135190255449633254515082062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (91005219031820567648237224505813953016984270206184427435135190255449633254515082062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P00AtanP3 * (q11EdgeS003G014082P00AtanDown ^ 2)) = q11EdgeS003G014082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00AtanDown ^ 2) 3 q11EdgeS003G014082P00AtanP3 q11EdgeS003G014082P00AtanP4 q11EdgeS003G014082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b8730d05ad3a4e46 : q11EdgeS003G014082P00AtanP5 = N3.frac (1580639657850378855039007807346005725710507147409333835810631459681628482201184678222983711200194521666025390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanP5_exact : (q11EdgeS003G014082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G014082P00AtanP5 = N3.frac (1580639657850378855039007807346005725710507147409333835810631459681628482201184678222983711200194521666025390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8730d05ad3a4e46
  have hBridge2 : q11EdgeS003G014082P00AtanP4 = N3.frac (91005219031820567648237224505813953016984270206184427435135190255449633254515082062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a47031854e7d107a
  have hBridge3 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge10 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91005219031820567648237224505813953016984270206184427435135190255449633254515082062890625 : Int) * (17368670441831450373025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1580639657850378855039007807346005725710507147409333835810631459681628482201184678222983711200194521666025390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P00AtanP4 * (q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (1580639657850378855039007807346005725710507147409333835810631459681628482201184678222983711200194521666025390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1580639657850378855039007807346005725710507147409333835810631459681628482201184678222983711200194521666025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1580639657850378855039007807346005725710507147409333835810631459681628482201184678222983711200194521666025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P00AtanP4 * (q11EdgeS003G014082P00AtanDown ^ 2)) = q11EdgeS003G014082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00AtanDown ^ 2) 4 q11EdgeS003G014082P00AtanP4 q11EdgeS003G014082P00AtanP5 q11EdgeS003G014082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ed2f39502566b445 : q11EdgeS003G014082P00AtanP6 = N3.frac (27453609304492452253305244674078547749908563010213513322420681187468487519964501185099273165352713622716729881595694271129277587890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanP6_exact : (q11EdgeS003G014082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G014082P00AtanP6 = N3.frac (27453609304492452253305244674078547749908563010213513322420681187468487519964501185099273165352713622716729881595694271129277587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed2f39502566b445
  have hBridge2 : q11EdgeS003G014082P00AtanP5 = N3.frac (1580639657850378855039007807346005725710507147409333835810631459681628482201184678222983711200194521666025390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8730d05ad3a4e46
  have hBridge3 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131790251695 : Int) * (-131790251695 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17368670441831450373025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P00AtanDown ^ 2) = (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanDown) := pow_two q11EdgeS003G014082P00AtanDown
  have hBridge10 : (q11EdgeS003G014082P00AtanDown ^ 2) = N3.frac (17368670441831450373025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1580639657850378855039007807346005725710507147409333835810631459681628482201184678222983711200194521666025390625 : Int) * (17368670441831450373025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27453609304492452253305244674078547749908563010213513322420681187468487519964501185099273165352713622716729881595694271129277587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P00AtanP5 * (q11EdgeS003G014082P00AtanDown ^ 2)) = N3.frac (27453609304492452253305244674078547749908563010213513322420681187468487519964501185099273165352713622716729881595694271129277587890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27453609304492452253305244674078547749908563010213513322420681187468487519964501185099273165352713622716729881595694271129277587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27453609304492452253305244674078547749908563010213513322420681187468487519964501185099273165352713622716729881595694271129277587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P00AtanP5 * (q11EdgeS003G014082P00AtanDown ^ 2)) = q11EdgeS003G014082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P00AtanDown ^ 2) 5 q11EdgeS003G014082P00AtanP5 q11EdgeS003G014082P00AtanP6 q11EdgeS003G014082P00AtanP5_exact hBridge19
def q11EdgeS003G014082P00AtanSeries : QI := ⟨((-3688848238028945764910087136574558706720606121676309759522167189131981620915707148058956372445354540106162671277917439277064088815725358258837343584837407317755 : Rat) / (9009 * 2 ^ 520)), ((-3688848237995807220561167460273148354102912613538298150605658861227728924503569598762039100076862690857947248743978875416906342352698797113587039079820168028421 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G014082P00AtanShifted : QI := ⟨((1853227535548172656552233665277740228068833670030969644292112294864528507527665669271799060540497951235476952798718607001680658893957820992083032147532553755846475763715784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1853227535563974345896050726902995343358505306820737806261720921479692184192672435877519499930547567391953718591878858593338397070471689417121721043190420488177503472186441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G014082P00AtanPositive : QI := ⟨((21308145442896522584076917900962403113570927507111188751626061405192924969992029216731086447769339784094723107405974235816890818389260405989982050935424523655307416259959570377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21308145442912324273494459902553999084127971208847756515501469352290093573378173413174752060588913682913558323853544663787979401909037246114325835491637094152682035731061948471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G014082P00AtanValue : QI := ⟨((794458214937 : Rat) / 549755813888), ((397229107469 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d782c6e3001ed70f : q11EdgeS003G014082P00AtanSeries.lo = N3.frac (-3688848238028945764910087136574558706720606121676309759522167189131981620915707148058956372445354540106162671277917439277064088815725358258837343584837407317755) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b60999a9a2ac69f : q11EdgeS003G014082P00AtanSeries.hi = N3.frac (-3688848237995807220561167460273148354102912613538298150605658861227728924503569598762039100076862690857947248743978875416906342352698797113587039079820168028421) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanSeries_exact : atser q11EdgeS003G014082P00AtanRatio = q11EdgeS003G014082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082P00AtanRatio q11EdgeS003G014082P00AtanDown q11EdgeS003G014082P00AtanUp q11EdgeS003G014082P00AtanH0 q11EdgeS003G014082P00AtanP6 q11EdgeS003G014082P00AtanSeries
    q11EdgeS003G014082P00AtanDown_exact q11EdgeS003G014082P00AtanUp_exact q11EdgeS003G014082P00AtanH0_exact q11EdgeS003G014082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P00AtanDown = N3.frac (-131790251695) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082P00AtanUp = N3.frac (-65895125847) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G014082P00AtanH0 = N3.frac (1781002362525346789361692942087413550597140118961230782946344532534272894008380004107485829459579011069585678762117767821793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efbef348fdfce10d
  have hBridge7 : q11EdgeS003G014082P00AtanP6 = N3.frac (27453609304492452253305244674078547749908563010213513322420681187468487519964501185099273165352713622716729881595694271129277587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed2f39502566b445
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-131790251695 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131790251694 rfl
  have hBridge11 : q11EdgeS003G014082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-131790251695 : Int) * (1781002362525346789361692942087413550597140118961230782946344532534272894008380004107485829459579011069585678762117767821793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-234718749626605089187137661229005290524750713825082846831480659622878940915180458180530691298123763697599887763426916652465671376189135 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanH0) = N3.frac (-234718749626605089187137661229005290524750713825082846831480659622878940915180458180530691298123763697599887763426916652465671376189135) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G014082P00AtanDown) = N3.frac (131790251695) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-131790251695) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (131790251695 : Int) * (27453609304492452253305244674078547749908563010213513322420681187468487519964501185099273165352713622716729881595694271129277587890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3618118080175254176690868091260370050160525432351805776452057260369823450137087948649358994023393481789093100782824096220397065191627952880859375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G014082P00AtanDown) * q11EdgeS003G014082P00AtanP6) = N3.frac (3618118080175254176690868091260370050160525432351805776452057260369823450137087948649358994023393481789093100782824096220397065191627952880859375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3618118080175254176690868091260370050160525432351805776452057260369823450137087948649358994023393481789093100782824096220397065191627952880859375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3618118080175254176690868091260370050160525432351805776452057260369823450137087948649358994023393481789093100782824096220397065191627952880859375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G014082P00AtanDown) * q11EdgeS003G014082P00AtanP6) / (13 : Rat)) = N3.frac (3618118080175254176690868091260370050160525432351805776452057260369823450137087948649358994023393481789093100782824096220397065191627952880859375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-234718749626605089187137661229005290524750713825082846831480659622878940915180458180530691298123763697599887763426916652465671376189135 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3618118080175254176690868091260370050160525432351805776452057260369823450137087948649358994023393481789093100782824096220397065191627952880859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3688848238028945764910087136574558706720606121676309759522167189131981620915707148058956372445354540106162671277917439277064088815725358258837343584837407317755 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanH0) - (((-q11EdgeS003G014082P00AtanDown) * q11EdgeS003G014082P00AtanP6) / (13 : Rat))) = N3.frac (-3688848238028945764910087136574558706720606121676309759522167189131981620915707148058956372445354540106162671277917439277064088815725358258837343584837407317755) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-234718749626605089187137661229005290524750713825082846831480659622878940915180458180530691298123763697599887763426916652465671376189135 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3618118080175254176690868091260370050160525432351805776452057260369823450137087948649358994023393481789093100782824096220397065191627952880859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3688848238023931053250964234285665163546119248786787271272927586325819069552834572757066368548526528540446247912157756239379094618363887926481747242144536224005 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanH0) + (((-q11EdgeS003G014082P00AtanDown) * q11EdgeS003G014082P00AtanP6) / (13 : Rat))) = N3.frac (-3688848238023931053250964234285665163546119248786787271272927586325819069552834572757066368548526528540446247912157756239379094618363887926481747242144536224005) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-65895125847 : Int) * 1099511627776 - (-131790251695 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G014082P00AtanUp - q11EdgeS003G014082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3688848238023931053250964234285665163546119248786787271272927586325819069552834572757066368548526528540446247912157756239379094618363887926481747242144536224005 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3688848237995807220561167460273148354102912613538298150605658861227728924503569598762039100076862690857947248743978875416906342352698797113587039079820168028421 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanH0) + (((-q11EdgeS003G014082P00AtanDown) * q11EdgeS003G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P00AtanUp - q11EdgeS003G014082P00AtanDown)) = N3.frac (-3688848237995807220561167460273148354102912613538298150605658861227728924503569598762039100076862690857947248743978875416906342352698797113587039079820168028421) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G014082P00AtanSeries.lo = N3.frac (-3688848238028945764910087136574558706720606121676309759522167189131981620915707148058956372445354540106162671277917439277064088815725358258837343584837407317755) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d782c6e3001ed70f
  have hBridge53 : q11EdgeS003G014082P00AtanSeries.hi = N3.frac (-3688848237995807220561167460273148354102912613538298150605658861227728924503569598762039100076862690857947248743978875416906342352698797113587039079820168028421) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b60999a9a2ac69f
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3688848238028945764910087136574558706720606121676309759522167189131981620915707148058956372445354540106162671277917439277064088815725358258837343584837407317755 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3688848238028945764910087136574558706720606121676309759522167189131981620915707148058956372445354540106162671277917439277064088815725358258837343584837407317755 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanH0) - (((-q11EdgeS003G014082P00AtanDown) * q11EdgeS003G014082P00AtanP6) / (13 : Rat))) = q11EdgeS003G014082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3688848237995807220561167460273148354102912613538298150605658861227728924503569598762039100076862690857947248743978875416906342352698797113587039079820168028421 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3688848237995807220561167460273148354102912613538298150605658861227728924503569598762039100076862690857947248743978875416906342352698797113587039079820168028421 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G014082P00AtanDown * q11EdgeS003G014082P00AtanH0) + (((-q11EdgeS003G014082P00AtanDown) * q11EdgeS003G014082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P00AtanUp - q11EdgeS003G014082P00AtanDown)) = q11EdgeS003G014082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bd2943b64f956eb2 : q11EdgeS003G014082P00AtanShifted.lo = N3.frac (1853227535548172656552233665277740228068833670030969644292112294864528507527665669271799060540497951235476952798718607001680658893957820992083032147532553755846475763715784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e4bace34e355f0a : q11EdgeS003G014082P00AtanShifted.hi = N3.frac (1853227535563974345896050726902995343358505306820737806261720921479692184192672435877519499930547567391953718591878858593338397070471689417121721043190420488177503472186441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanShifted_exact : atanS q11EdgeS003G014082P00AtanReduced = q11EdgeS003G014082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082P00AtanReduced q11EdgeS003G014082P00AtanRatio q11EdgeS003G014082P00AtanIndex q11EdgeS003G014082P00AtanSeries q11EdgeS003G014082P00AtanShifted
    q11EdgeS003G014082P00AtanIndex_exact q11EdgeS003G014082P00AtanRatio_exact q11EdgeS003G014082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G014082P00AtanSeries.lo = N3.frac (-3688848238028945764910087136574558706720606121676309759522167189131981620915707148058956372445354540106162671277917439277064088815725358258837343584837407317755) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d782c6e3001ed70f
  have hBridge9 : q11EdgeS003G014082P00AtanSeries.hi = N3.frac (-3688848237995807220561167460273148354102912613538298150605658861227728924503569598762039100076862690857947248743978875416906342352698797113587039079820168028421) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b60999a9a2ac69f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3688848238028945764910087136574558706720606121676309759522167189131981620915707148058956372445354540106162671277917439277064088815725358258837343584837407317755 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1853227535548172656552233665277740228068833670030969644292112294864528507527665669271799060540497951235476952798718607001680658893957820992083032147532553755846475763715784649 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G014082P00AtanSeries.lo) = N3.frac (1853227535548172656552233665277740228068833670030969644292112294864528507527665669271799060540497951235476952798718607001680658893957820992083032147532553755846475763715784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3688848237995807220561167460273148354102912613538298150605658861227728924503569598762039100076862690857947248743978875416906342352698797113587039079820168028421 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1853227535563974345896050726902995343358505306820737806261720921479692184192672435877519499930547567391953718591878858593338397070471689417121721043190420488177503472186441783 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G014082P00AtanSeries.hi) = N3.frac (1853227535563974345896050726902995343358505306820737806261720921479692184192672435877519499930547567391953718591878858593338397070471689417121721043190420488177503472186441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G014082P00AtanShifted.lo = N3.frac (1853227535548172656552233665277740228068833670030969644292112294864528507527665669271799060540497951235476952798718607001680658893957820992083032147532553755846475763715784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd2943b64f956eb2
  have hBridge21 : q11EdgeS003G014082P00AtanShifted.hi = N3.frac (1853227535563974345896050726902995343358505306820737806261720921479692184192672435877519499930547567391953718591878858593338397070471689417121721043190420488177503472186441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e4bace34e355f0a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1853227535548172656552233665277740228068833670030969644292112294864528507527665669271799060540497951235476952798718607001680658893957820992083032147532553755846475763715784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1853227535548172656552233665277740228068833670030969644292112294864528507527665669271799060540497951235476952798718607001680658893957820992083032147532553755846475763715784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G014082P00AtanSeries.lo) = q11EdgeS003G014082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1853227535563974345896050726902995343358505306820737806261720921479692184192672435877519499930547567391953718591878858593338397070471689417121721043190420488177503472186441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1853227535563974345896050726902995343358505306820737806261720921479692184192672435877519499930547567391953718591878858593338397070471689417121721043190420488177503472186441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G014082P00AtanSeries.hi) = q11EdgeS003G014082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G014082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2901959e26f9d0f4 : q11EdgeS003G014082P00AtanPositive.lo = N3.frac (21308145442896522584076917900962403113570927507111188751626061405192924969992029216731086447769339784094723107405974235816890818389260405989982050935424523655307416259959570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c44ad6ad1ea6a3e : q11EdgeS003G014082P00AtanPositive.hi = N3.frac (21308145442912324273494459902553999084127971208847756515501469352290093573378173413174752060588913682913558323853544663787979401909037246114325835491637094152682035731061948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G014082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P00AtanPositive_exact : atanP q11EdgeS003G014082P00AtanMagnitude = q11EdgeS003G014082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082P00AtanMagnitude q11EdgeS003G014082P00AtanReduced q11EdgeS003G014082P00AtanShifted q11EdgeS003G014082P00AtanPositive
    q11EdgeS003G014082P00AtanReduced_exact q11EdgeS003G014082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P00AtanMagnitude = N3.frac (430152851986527522039) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (1 : Int) * 54350358490000000000 < (430152851986527522039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375802493496527522038 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082P00AtanShifted.lo = N3.frac (1853227535548172656552233665277740228068833670030969644292112294864528507527665669271799060540497951235476952798718607001680658893957820992083032147532553755846475763715784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd2943b64f956eb2
  have hBridge24 : q11EdgeS003G014082P00AtanShifted.hi = N3.frac (1853227535563974345896050726902995343358505306820737806261720921479692184192672435877519499930547567391953718591878858593338397070471689417121721043190420488177503472186441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e4bace34e355f0a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1853227535563974345896050726902995343358505306820737806261720921479692184192672435877519499930547567391953718591878858593338397070471689417121721043190420488177503472186441783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21308145442896522584076917900962403113570927507111188751626061405192924969992029216731086447769339784094723107405974235816890818389260405989982050935424523655307416259959570377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P00AtanShifted.hi) = N3.frac (21308145442896522584076917900962403113570927507111188751626061405192924969992029216731086447769339784094723107405974235816890818389260405989982050935424523655307416259959570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1853227535548172656552233665277740228068833670030969644292112294864528507527665669271799060540497951235476952798718607001680658893957820992083032147532553755846475763715784649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21308145442912324273494459902553999084127971208847756515501469352290093573378173413174752060588913682913558323853544663787979401909037246114325835491637094152682035731061948471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P00AtanShifted.lo) = N3.frac (21308145442912324273494459902553999084127971208847756515501469352290093573378173413174752060588913682913558323853544663787979401909037246114325835491637094152682035731061948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082P00AtanPositive.lo = N3.frac (21308145442896522584076917900962403113570927507111188751626061405192924969992029216731086447769339784094723107405974235816890818389260405989982050935424523655307416259959570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2901959e26f9d0f4
  have hBridge46 : q11EdgeS003G014082P00AtanPositive.hi = N3.frac (21308145442912324273494459902553999084127971208847756515501469352290093573378173413174752060588913682913558323853544663787979401909037246114325835491637094152682035731061948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c44ad6ad1ea6a3e
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21308145442896522584076917900962403113570927507111188751626061405192924969992029216731086447769339784094723107405974235816890818389260405989982050935424523655307416259959570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21308145442896522584076917900962403113570927507111188751626061405192924969992029216731086447769339784094723107405974235816890818389260405989982050935424523655307416259959570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P00AtanShifted.hi) = q11EdgeS003G014082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21308145442912324273494459902553999084127971208847756515501469352290093573378173413174752060588913682913558323853544663787979401909037246114325835491637094152682035731061948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21308145442912324273494459902553999084127971208847756515501469352290093573378173413174752060588913682913558323853544663787979401909037246114325835491637094152682035731061948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P00AtanShifted.lo) = q11EdgeS003G014082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082P00AtanValue_exact : atanI q11EdgeS003G014082P00AtanArgument = q11EdgeS003G014082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082P00AtanArgument q11EdgeS003G014082P00AtanMagnitude q11EdgeS003G014082P00AtanPositive q11EdgeS003G014082P00AtanValue
    q11EdgeS003G014082P00AtanMagnitude_exact q11EdgeS003G014082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P00AtanArgument = N3.frac (430152851986527522039) (54350358490000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54350358490000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54350358489999999999 rfl
  have hInt7 : (0 : Int) * 54350358490000000000 ≤ (430152851986527522039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430152851986527522039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P00AtanPositive.lo = N3.frac (21308145442896522584076917900962403113570927507111188751626061405192924969992029216731086447769339784094723107405974235816890818389260405989982050935424523655307416259959570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2901959e26f9d0f4
  have hBridge10 : q11EdgeS003G014082P00AtanPositive.hi = N3.frac (21308145442912324273494459902553999084127971208847756515501469352290093573378173413174752060588913682913558323853544663787979401909037246114325835491637094152682035731061948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c44ad6ad1ea6a3e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1588916429874 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21308145442896522584076917900962403113570927507111188751626061405192924969992029216731086447769339784094723107405974235816890818389260405989982050935424523655307416259959570377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8254106984243989014668363921640548061430354237018184363401364716674407020262118111957104990845000217695806810196976069518568820645796880489779380281282985672957197164899991552 rfl
  have hInt13 : (21308145442896522584076917900962403113570927507111188751626061405192924969992029216731086447769339784094723107405974235816890818389260405989982050935424523655307416259959570377 : Int) * 1099511627776 < ((1588916429874 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6490881009024182038806049067719372319729509859382800980826121250914627665642738420514585140037035058190362258455618270342450311465143872518938972245061206327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G014082P00AtanPositive.lo) = N3.frac (1588916429874) 1099511627776 := root129_rdn_cert (1588916429874 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1588916429876 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21308145442912324273494459902553999084127971208847756515501469352290093573378173413174752060588913682913558323853544663787979401909037246114325835491637094152682035731061948471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10883260244068217460018819281178317639012750142595400988028223898905323250387549814971685344983197506391087160436951262177510661917800928710594188796460582813317128443444330495 rfl
  have hInt17 : (21308145442912324273494459902553999084127971208847756515501469352290093573378173413174752060588913682913558323853544663787979401909037246114325835491637094152682035731061948471 : Int) * 1099511627776 ≤ (1588916429876 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3861727749199953593455593708181602742147113953805584356199262068683711435517306717500004785898837769495081908215643077683508470193139824298124163729883609186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G014082P00AtanPositive.hi) = N3.frac (1588916429876) 1099511627776 := root129_rup_cert (1588916429876 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082P00AtanValue.lo = N3.frac (794458214937) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G014082P00AtanValue.hi = N3.frac (397229107469) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1588916429874 : Int) * 549755813888 = (794458214937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082P00AtanPositive.lo) = q11EdgeS003G014082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1588916429876 : Int) * 274877906944 = (397229107469 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082P00AtanPositive.hi) = q11EdgeS003G014082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082P00 : EV := ⟨⟨((-134436824985 : Rat) / 1099511627776), ((-134436824981 : Rat) / 1099511627776)⟩, ⟨((1670726496719 : Rat) / 2199023255552), ((1670726496721 : Rat) / 2199023255552)⟩, ⟨((794458214937 : Rat) / 549755813888), ((397229107469 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G014082P00AtU_exact : edge q11EdgeS003G014082P00U q11EdgeS003G014082Y = q11EdgeS003G014082P00 := by
  refine q11Edge082_exact q11EdgeS003G014082P00U q11EdgeS003G014082Y q11EdgeS003G014082P00LogArgument q11EdgeS003G014082P00AtanArgument q11EdgeS003G014082P00LogValue q11EdgeS003G014082P00AtanValue q11EdgeS003G014082P00
    q11EdgeS003G014082P00LogArgument_exact q11EdgeS003G014082P00AtanArgument_exact q11EdgeS003G014082P00LogValue_exact q11EdgeS003G014082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P00U = N3.frac (430152851986527522039) (202816461802779805000) := rfl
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
  have hInt18 : (0 : Int) * 202816461802779805000 ≤ (430152851986527522039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430152851986527522039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082P00LogValue.lo = N3.frac (1670726496719) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G014082P00LogValue.hi = N3.frac (1670726496721) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1670726496719 : Int) * (2199023255552 : Int) = (1670726496719 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.lo) = N3.frac (1670726496719) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1670726496721 : Int) * (2199023255552 : Int) = (1670726496721 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.hi) = N3.frac (1670726496721) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082P00AtanValue.lo = N3.frac (794458214937) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G014082P00AtanValue.hi = N3.frac (397229107469) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1670726496719 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-528296758833 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.lo) - (1 : Rat)) = N3.frac (-528296758833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (430152851986527522039 : Int) * (-528296758833 : Int) * (445998116113086701754499727360000 : Int) = (-227248357507253675275754675420487 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.lo) - (1 : Rat))) = N3.frac (-227248357507253675275754675420487) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (794458214937 : Int) * (174218014106674492872851456 : Int) = (67467326229924098070515625 : Int) * 40563292360555961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082P00AtanValue.lo) = N3.frac (67467326229924098070515625) (174218014106674492872851456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (174218014106674492872851456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-227248357507253675275754675420487 : Int) * 174218014106674492872851456 + (67467326229924098070515625 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (-54532002358647984215234675420487 : Int) * 445998116113086701754499727360000 * 174218014106674492872851456 := rfl
  have hBridge57 : ((q11EdgeS003G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P00AtanValue.lo)) = N3.frac (-54532002358647984215234675420487) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1670726496721 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-528296758831 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.hi) - (1 : Rat)) = N3.frac (-528296758831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (430152851986527522039 : Int) * (-528296758831 : Int) * (445998116113086701754499727360000 : Int) = (-227248357506393369571781620376409 : Int) * 202816461802779805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.hi) - (1 : Rat))) = N3.frac (-227248357506393369571781620376409) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (87109007053337246436425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (397229107469 : Int) * (87109007053337246436425728 : Int) = (33733663115004510252828125 : Int) * 40563292360555961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082P00AtanValue.hi) = N3.frac (33733663115004510252828125) (87109007053337246436425728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (87109007053337246436425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (445998116113086701754499727360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-227248357506393369571781620376409 : Int) * 87109007053337246436425728 + (33733663115004510252828125 : Int) * 445998116113086701754499727360000) * (445998116113086701754499727360000 : Int) = (-54532002357570277077301620376409 : Int) * 445998116113086701754499727360000 * 87109007053337246436425728 := rfl
  have hBridge77 : ((q11EdgeS003G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P00AtanValue.hi)) = N3.frac (-54532002357570277077301620376409) (445998116113086701754499727360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-134436824985 : Int) * 445998116113086701754499727360000 ≤ (-54532002358647984215234675420487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293028916826740373907857460953088 rfl
  have hInt80 : (-54532002358647984215234675420487 : Int) * 1099511627776 < ((-134436824985 : Int)+1) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152969199286346327846642266406911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P00AtanValue.lo))) = N3.frac (-134436824985) 1099511627776 := root129_rdn_cert (-134436824985 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (445998116113086701754499727360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-134436824981 : Int)-1) * 445998116113086701754499727360000 < (-54532002357570277077301620376409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139986097982067776275167487983615 rfl
  have hInt84 : (-54532002357570277077301620376409 : Int) * 1099511627776 ≤ (-134436824981 : Int) * 445998116113086701754499727360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306012018131018925479332239376384 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P00AtanValue.hi))) = N3.frac (-134436824981) 1099511627776 := root129_rup_cert (-134436824981 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082P00.g.lo = N3.frac (-134436824985) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-134436824985 : Int) * 1099511627776 = (-134436824985 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P00AtanValue.lo))) = q11EdgeS003G014082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082P00.g.hi = N3.frac (-134436824981) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-134436824981 : Int) * 1099511627776 = (-134436824981 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P00AtanValue.hi))) = q11EdgeS003G014082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082P00.l.lo = N3.frac (1670726496719) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1670726496719 : Int) * 2199023255552 = (1670726496719 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.lo) = q11EdgeS003G014082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082P00.l.hi = N3.frac (1670726496721) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1670726496721 : Int) * 2199023255552 = (1670726496721 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P00LogValue.hi) = q11EdgeS003G014082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082P00.a.lo = N3.frac (794458214937) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (794458214937 : Int) * 549755813888 = (794458214937 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G014082P00AtanValue.lo = q11EdgeS003G014082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082P00.a.hi = N3.frac (397229107469) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (397229107469 : Int) * 274877906944 = (397229107469 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G014082P00AtanValue.hi = q11EdgeS003G014082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082P00_exact : edge (q11EdgeS003G014082X - pinnedEdge 0) q11EdgeS003G014082Y = q11EdgeS003G014082P00 := by
  rw [q11EdgeS003G014082P00U_exact]
  exact q11EdgeS003G014082P00AtU_exact

end Li2Lean.P0.Q11Data
end
