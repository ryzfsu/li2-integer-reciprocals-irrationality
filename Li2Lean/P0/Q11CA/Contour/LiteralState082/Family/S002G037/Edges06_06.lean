/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G037.Coordinates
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
def q11EdgeS002G037082P06U : Rat := ((6985037096791063339449 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082P06LogArgument : Rat := ((49861331666073777557402091607228203799623601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082P06AtanArgument : Rat := ((6985037096791063339449 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082P06U_exact : q11EdgeS002G037082X - pinnedEdge 6 = q11EdgeS002G037082P06U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 32 - (32 : Int) * 5040830206232774005000) * (5040830206232774005000 : Int) = (6985037096791063339449 : Int) * 5040830206232774005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G037082X - pinnedEdge 6) = N3.frac (6985037096791063339449) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082P06U = N3.frac (6985037096791063339449) (5040830206232774005000) := rfl
  have hInt9 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6985037096791063339449 : Int) * 5040830206232774005000 = (6985037096791063339449 : Int) * 5040830206232774005000 := rfl
  have hBridge12 : (q11EdgeS002G037082X - pinnedEdge 6) = q11EdgeS002G037082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082P06LogArgument_exact : q11EdgeS002G037082P06U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082P06LogArgument := by
  have hBridge1 : q11EdgeS002G037082P06U = N3.frac (6985037096791063339449) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6985037096791063339449 : Int) * (6985037096791063339449 : Int) * (25409969168068750907205373797403740025000000 : Int) = (48790743243547326759299591607228203799623601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082P06U * q11EdgeS002G037082P06U) = N3.frac (48790743243547326759299591607228203799623601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06U ^ 2) = (q11EdgeS002G037082P06U * q11EdgeS002G037082P06U) := pow_two q11EdgeS002G037082P06U
  have hBridge8 : (q11EdgeS002G037082P06U ^ 2) = N3.frac (48790743243547326759299591607228203799623601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48790743243547326759299591607228203799623601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (49861331666073777557402091607228203799623601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082P06U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (49861331666073777557402091607228203799623601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082P06LogArgument = N3.frac (49861331666073777557402091607228203799623601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49861331666073777557402091607228203799623601 : Int) * 25409969168068750907205373797403740025000000 = (49861331666073777557402091607228203799623601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082P06U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082P06AtanArgument_exact : q11EdgeS002G037082P06U / q11EdgeS002G037082Y = q11EdgeS002G037082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G037082P06U = N3.frac (6985037096791063339449) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6985037096791063339449 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (6985037096791063339449 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082P06U / q11EdgeS002G037082Y) = N3.frac (6985037096791063339449) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082P06AtanArgument = N3.frac (6985037096791063339449) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6985037096791063339449 : Int) * 1034692428950000000000 = (6985037096791063339449 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082P06U / q11EdgeS002G037082Y) = q11EdgeS002G037082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082P06LogK : Int := 1
def q11EdgeS002G037082P06LogDown : Rat := ((1078771752547 : Rat) / 1099511627776)
def q11EdgeS002G037082P06LogUp : Rat := ((269692938137 : Rat) / 274877906944)
def q11EdgeS002G037082P06LogY : Rat := ((-20739875229 : Rat) / 2178283380323)
theorem q11EdgeS002G037082P06LogK_exact : logRed q11EdgeS002G037082P06LogArgument = q11EdgeS002G037082P06LogK := by
  have hBridge1 : q11EdgeS002G037082P06LogArgument = N3.frac (49861331666073777557402091607228203799623601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3524198332385348902995713376839773596336401 : Int) * 49861331666073777557402091607228203799623601 + (-6915444121392668439112236949445211742517455 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082P06LogArgument.num = (49861331666073777557402091607228203799623601 : Int) ∧ q11EdgeS002G037082P06LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (3524198332385348902995713376839773596336401) (-6915444121392668439112236949445211742517455) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49861331666073777557402091607228203799623601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49861331666073777557402091607228203799623601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49861331666073777557402091607228203799623601 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25409969168068750907205373797403740025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25409969168068750907205373797403740025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25409969168068750907205373797403740025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50819938336137501814410747594807480050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49861331666073777557402091607228203799623601 : Int) * 1 * (50819938336137501814410747594807480050000000 : Int) = (49861331666073777557402091607228203799623601 : Int) * 25409969168068750907205373797403740025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082P06LogArgument / pow2z (1 : Int)) = N3.frac (49861331666073777557402091607228203799623601) (50819938336137501814410747594807480050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50819938336137501814410747594807480050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50819938336137501814410747594807480049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49861331666073777557402091607228203799623601 : Int) * 3 ≤ (4 : Int) * 50819938336137501814410747594807480050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53695758346328674585436715557545308801129197 rfl
  have hBridge42 : (q11EdgeS002G037082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50819938336137501814410747594807480050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50819938336137501814410747594807480049999999 rfl
  have hInt45 : (2 : Int) * 50819938336137501814410747594807480050000000 ≤ (49861331666073777557402091607228203799623601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47944118325946329043384779632069651298870803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G037082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G037082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49861331666073777557402091607228203799623601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G037082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G037082P06LogDown_exact : rdn (q11EdgeS002G037082P06LogArgument / pow2z q11EdgeS002G037082P06LogK) = q11EdgeS002G037082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P06LogArgument = N3.frac (49861331666073777557402091607228203799623601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50819938336137501814410747594807480050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49861331666073777557402091607228203799623601 : Int) * 1 * (50819938336137501814410747594807480050000000 : Int) = (49861331666073777557402091607228203799623601 : Int) * 25409969168068750907205373797403740025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P06LogArgument / pow2z q11EdgeS002G037082P06LogK) = N3.frac (49861331666073777557402091607228203799623601) (50819938336137501814410747594807480050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50819938336137501814410747594807480050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1078771752547 : Int) * 50819938336137501814410747594807480050000000 ≤ (49861331666073777557402091607228203799623601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38269221946236497847620116617574484266741376 rfl
  have hInt18 : (49861331666073777557402091607228203799623601 : Int) * 1099511627776 < ((1078771752547 : Int)+1) * 50819938336137501814410747594807480050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12550716389901003966790630977232995783258623 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082P06LogArgument / pow2z q11EdgeS002G037082P06LogK)) = N3.frac (1078771752547) 1099511627776 := root129_rdn_cert (1078771752547 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P06LogDown = N3.frac (1078771752547) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078771752547 : Int) * 1099511627776 = (1078771752547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082P06LogArgument / pow2z q11EdgeS002G037082P06LogK)) = q11EdgeS002G037082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P06LogUp_exact : rup (q11EdgeS002G037082P06LogArgument / pow2z q11EdgeS002G037082P06LogK) = q11EdgeS002G037082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G037082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P06LogArgument = N3.frac (49861331666073777557402091607228203799623601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50819938336137501814410747594807480050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49861331666073777557402091607228203799623601 : Int) * 1 * (50819938336137501814410747594807480050000000 : Int) = (49861331666073777557402091607228203799623601 : Int) * 25409969168068750907205373797403740025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P06LogArgument / pow2z q11EdgeS002G037082P06LogK) = N3.frac (49861331666073777557402091607228203799623601) (50819938336137501814410747594807480050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50819938336137501814410747594807480050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1078771752548 : Int)-1) * 50819938336137501814410747594807480050000000 < (49861331666073777557402091607228203799623601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38269221946236497847620116617574484266741375 rfl
  have hInt18 : (49861331666073777557402091607228203799623601 : Int) * 1099511627776 ≤ (1078771752548 : Int) * 50819938336137501814410747594807480050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12550716389901003966790630977232995783258624 rfl
  have hBridge19 : (rup (q11EdgeS002G037082P06LogArgument / pow2z q11EdgeS002G037082P06LogK)) = N3.frac (1078771752548) 1099511627776 := root129_rup_cert (1078771752548 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P06LogUp = N3.frac (269692938137) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078771752548 : Int) * 274877906944 = (269692938137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082P06LogArgument / pow2z q11EdgeS002G037082P06LogK)) = q11EdgeS002G037082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P06LogY_exact : logCoordinate q11EdgeS002G037082P06LogDown = q11EdgeS002G037082P06LogY := by
  have hBridge1 : q11EdgeS002G037082P06LogDown = N3.frac (1078771752547) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1078771752547 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-20739875229 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082P06LogDown - (1 : Rat)) = N3.frac (-20739875229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1078771752547 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2178283380323 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082P06LogDown + (1 : Rat)) = N3.frac (2178283380323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-20739875229 : Int) * 1099511627776 * (2178283380323 : Int) = (-20739875229 : Int) * 1099511627776 * (2178283380323 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082P06LogDown - (1 : Rat)) / (q11EdgeS002G037082P06LogDown + (1 : Rat))) = N3.frac (-20739875229) (2178283380323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082P06LogDown = ((q11EdgeS002G037082P06LogDown - (1 : Rat)) / (q11EdgeS002G037082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082P06LogDown = N3.frac (-20739875229) (2178283380323) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt23 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-20739875229 : Int) * 2178283380323 = (-20739875229 : Int) * 2178283380323 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082P06LogDown = q11EdgeS002G037082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082P06LogH0 : Rat := ((926014171139736434759186214183928217002949906281317422959731662726586811926850814306849432270447255198581967111014610793320428 : Rat) / 925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865)
def q11EdgeS002G037082P06LogH1 : Rat := ((195163849661723621599487708602087041291438918293555835763624723597113308524823203408421956845613124929 : Rat) / 585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555)
def q11EdgeS002G037082P06LogH2 : Rat := ((8226310835197086213671981840359945687753722608683128764011172228587845016928 : Rat) / 41128890796153504881714088774122146940857157597312885916392401053442514666265)
def q11EdgeS002G037082P06LogH3 : Rat := ((247674228826176178620243117400175220823711463439335 : Rat) / 1733597360049404047445395463306534512842187267278557)
def q11EdgeS002G037082P06LogH4 : Rat := ((52197974616725980489649588 : Rat) / 469746930014148150894848571)
def q11EdgeS002G037082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P06LogP1 : Rat := ((430142424514487802441 : Rat) / 4744918484991395463584329)
def q11EdgeS002G037082P06LogP2 : Rat := ((185022505367201837185507412828569445558481 : Rat) / 22514251429213039577212928094890058608340094380241)
def q11EdgeS002G037082P06LogP3 : Rat := ((79586029048393030532727297194919143044547117005084677640052121 : Rat) / 106828287782216895796659970841875706339888721031981521860759483255694843289)
def q11EdgeS002G037082P06LogP4 : Rat := ((34233327492356232648166651667634003337331690426450719961378736035432609737991027361 : Rat) / 506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081)
def q11EdgeS002G037082P06LogP5 : Rat := ((14725206486760580814575770064564731084366089314962147824944984952649170936721405494159443521136793588201 : Rat) / 2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649)
def q11EdgeS002G037082P06LogP6 : Rat := ((6333936019691659265092925651434383575740599342127949996864170029729372878323980368419022260807831387273560006566551596598641 : Rat) / 11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521)
theorem q11EdgeS002G037082P06LogH6_exact : hsum (q11EdgeS002G037082P06LogY ^ 2) 6 0 = q11EdgeS002G037082P06LogH6 := by
  have hBridge1 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt2 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge6 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge8 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082P06LogH5_exact : hsum (q11EdgeS002G037082P06LogY ^ 2) 5 1 = q11EdgeS002G037082P06LogH5 := by
  have hBridge1 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt2 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge6 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge8 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430142424514487802441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4744918484991395463584329 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH6)) = q11EdgeS002G037082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 5 0 q11EdgeS002G037082P06LogH6 q11EdgeS002G037082P06LogH5 q11EdgeS002G037082P06LogH6_exact hBridge32
theorem q11EdgeS002G037082P06LogH4_exact : hsum (q11EdgeS002G037082P06LogY ^ 2) 4 2 = q11EdgeS002G037082P06LogH4 := by
  have hBridge1 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt2 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge6 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge8 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P06LogH4 = N3.frac (52197974616725980489649588) (469746930014148150894848571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52194103334905350099427619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430142424514487802441 : Int) * (1 : Int) * (52194103334905350099427619 : Int) = (430142424514487802441 : Int) * 4744918484991395463584329 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH5) = N3.frac (430142424514487802441) (52194103334905350099427619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52194103334905350099427619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (469746930014148150894848571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52194103334905350099427619 + (430142424514487802441 : Int) * 9) * (469746930014148150894848571 : Int) = (52197974616725980489649588 : Int) * 9 * 52194103334905350099427619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH5)) = N3.frac (52197974616725980489649588) (469746930014148150894848571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (469746930014148150894848571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (469746930014148150894848571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52197974616725980489649588 : Int) * 469746930014148150894848571 = (52197974616725980489649588 : Int) * 469746930014148150894848571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH5)) = q11EdgeS002G037082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 4 1 q11EdgeS002G037082P06LogH5 q11EdgeS002G037082P06LogH4 q11EdgeS002G037082P06LogH5_exact hBridge32
theorem q11EdgeS002G037082P06LogH3_exact : hsum (q11EdgeS002G037082P06LogY ^ 2) 3 3 = q11EdgeS002G037082P06LogH3 := by
  have hBridge1 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt2 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge6 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge8 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P06LogH3 = N3.frac (247674228826176178620243117400175220823711463439335) (1733597360049404047445395463306534512842187267278557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P06LogH4 = N3.frac (52197974616725980489649588) (469746930014148150894848571) := rfl
  have hInt19 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (469746930014148150894848571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (247656765721343435349342209043790644691741038182651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430142424514487802441 : Int) * (52197974616725980489649588 : Int) * (247656765721343435349342209043790644691741038182651 : Int) = (2494729261820467271558336626368018852917893812 : Int) * 4744918484991395463584329 * 469746930014148150894848571 := rfl
  have hBridge23 : ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH4) = N3.frac (2494729261820467271558336626368018852917893812) (247656765721343435349342209043790644691741038182651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (247656765721343435349342209043790644691741038182651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1733597360049404047445395463306534512842187267278557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 247656765721343435349342209043790644691741038182651 + (2494729261820467271558336626368018852917893812 : Int) * 7) * (1733597360049404047445395463306534512842187267278557 : Int) = (247674228826176178620243117400175220823711463439335 : Int) * 7 * 247656765721343435349342209043790644691741038182651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH4)) = N3.frac (247674228826176178620243117400175220823711463439335) (1733597360049404047445395463306534512842187267278557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1733597360049404047445395463306534512842187267278557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1733597360049404047445395463306534512842187267278557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247674228826176178620243117400175220823711463439335 : Int) * 1733597360049404047445395463306534512842187267278557 = (247674228826176178620243117400175220823711463439335 : Int) * 1733597360049404047445395463306534512842187267278557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH4)) = q11EdgeS002G037082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 3 2 q11EdgeS002G037082P06LogH4 q11EdgeS002G037082P06LogH3 q11EdgeS002G037082P06LogH4_exact hBridge32
theorem q11EdgeS002G037082P06LogH2_exact : hsum (q11EdgeS002G037082P06LogY ^ 2) 2 4 = q11EdgeS002G037082P06LogH2 := by
  have hBridge1 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt2 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge6 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge8 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P06LogH2 = N3.frac (8226310835197086213671981840359945687753722608683128764011172228587845016928) (41128890796153504881714088774122146940857157597312885916392401053442514666265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P06LogH3 = N3.frac (247674228826176178620243117400175220823711463439335) (1733597360049404047445395463306534512842187267278557) := rfl
  have hInt19 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1733597360049404047445395463306534512842187267278557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8225778159230700976342817754824429388171431519462577183278480210688502933253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430142424514487802441 : Int) * (247674228826176178620243117400175220823711463439335 : Int) * (8225778159230700976342817754824429388171431519462577183278480210688502933253 : Int) = (106535193277047465832817107103259916458217844110316146538403579868416735 : Int) * 4744918484991395463584329 * 1733597360049404047445395463306534512842187267278557 := rfl
  have hBridge23 : ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH3) = N3.frac (106535193277047465832817107103259916458217844110316146538403579868416735) (8225778159230700976342817754824429388171431519462577183278480210688502933253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8225778159230700976342817754824429388171431519462577183278480210688502933253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41128890796153504881714088774122146940857157597312885916392401053442514666265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8225778159230700976342817754824429388171431519462577183278480210688502933253 + (106535193277047465832817107103259916458217844110316146538403579868416735 : Int) * 5) * (41128890796153504881714088774122146940857157597312885916392401053442514666265 : Int) = (8226310835197086213671981840359945687753722608683128764011172228587845016928 : Int) * 5 * 8225778159230700976342817754824429388171431519462577183278480210688502933253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH3)) = N3.frac (8226310835197086213671981840359945687753722608683128764011172228587845016928) (41128890796153504881714088774122146940857157597312885916392401053442514666265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41128890796153504881714088774122146940857157597312885916392401053442514666265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41128890796153504881714088774122146940857157597312885916392401053442514666265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8226310835197086213671981840359945687753722608683128764011172228587845016928 : Int) * 41128890796153504881714088774122146940857157597312885916392401053442514666265 = (8226310835197086213671981840359945687753722608683128764011172228587845016928 : Int) * 41128890796153504881714088774122146940857157597312885916392401053442514666265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH3)) = q11EdgeS002G037082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 2 3 q11EdgeS002G037082P06LogH3 q11EdgeS002G037082P06LogH2 q11EdgeS002G037082P06LogH3_exact hBridge32
theorem q11EdgeS002G037082P06LogH1_exact : hsum (q11EdgeS002G037082P06LogY ^ 2) 1 5 = q11EdgeS002G037082P06LogH1 := by
  have hBridge1 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt2 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge6 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge8 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P06LogH1 = N3.frac (195163849661723621599487708602087041291438918293555835763624723597113308524823203408421956845613124929) (585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P06LogH2 = N3.frac (8226310835197086213671981840359945687753722608683128764011172228587845016928) (41128890796153504881714088774122146940857157597312885916392401053442514666265) := rfl
  have hInt19 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41128890796153504881714088774122146940857157597312885916392401053442514666265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (195153234205861237172191259648854356521308221951470076488929680486248724718100874628863091308118961185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430142424514487802441 : Int) * (8226310835197086213671981840359945687753722608683128764011172228587845016928 : Int) * (195153234205861237172191259648854356521308221951470076488929680486248724718100874628863091308118961185 : Int) = (3538485287461475765482984410894923376898780695253091565014370288194602240776259852955179164721248 : Int) * 4744918484991395463584329 * 41128890796153504881714088774122146940857157597312885916392401053442514666265 := rfl
  have hBridge23 : ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH2) = N3.frac (3538485287461475765482984410894923376898780695253091565014370288194602240776259852955179164721248) (195153234205861237172191259648854356521308221951470076488929680486248724718100874628863091308118961185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195153234205861237172191259648854356521308221951470076488929680486248724718100874628863091308118961185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 195153234205861237172191259648854356521308221951470076488929680486248724718100874628863091308118961185 + (3538485287461475765482984410894923376898780695253091565014370288194602240776259852955179164721248 : Int) * 3) * (585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555 : Int) = (195163849661723621599487708602087041291438918293555835763624723597113308524823203408421956845613124929 : Int) * 3 * 195153234205861237172191259648854356521308221951470076488929680486248724718100874628863091308118961185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH2)) = N3.frac (195163849661723621599487708602087041291438918293555835763624723597113308524823203408421956845613124929) (585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195163849661723621599487708602087041291438918293555835763624723597113308524823203408421956845613124929 : Int) * 585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555 = (195163849661723621599487708602087041291438918293555835763624723597113308524823203408421956845613124929 : Int) * 585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH2)) = q11EdgeS002G037082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 1 4 q11EdgeS002G037082P06LogH2 q11EdgeS002G037082P06LogH1 q11EdgeS002G037082P06LogH2_exact hBridge32
theorem q11EdgeS002G037082P06LogH0_exact : hsum (q11EdgeS002G037082P06LogY ^ 2) 0 6 = q11EdgeS002G037082P06LogH0 := by
  have hBridge1 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt2 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge6 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge8 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P06LogH0 = N3.frac (926014171139736434759186214183928217002949906281317422959731662726586811926850814306849432270447255198581967111014610793320428) (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P06LogH1 = N3.frac (195163849661723621599487708602087041291438918293555835763624723597113308524823203408421956845613124929) (585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555) := rfl
  have hInt19 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430142424514487802441 : Int) * (195163849661723621599487708602087041291438918293555835763624723597113308524823203408421956845613124929 : Int) * (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 : Int) = (27982750490358266247082762481775881350055320247654695491448375102716905699874059879918267984013458964109106950662668050563 : Int) * 4744918484991395463584329 * 585459702617583711516573778946563069563924665854410229466789041458746174154302623886589273924356883555 := rfl
  have hBridge23 : ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH1) = N3.frac (27982750490358266247082762481775881350055320247654695491448375102716905699874059879918267984013458964109106950662668050563) (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 + (27982750490358266247082762481775881350055320247654695491448375102716905699874059879918267984013458964109106950662668050563 : Int) * 1) * (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 : Int) = (926014171139736434759186214183928217002949906281317422959731662726586811926850814306849432270447255198581967111014610793320428 : Int) * 1 * 925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH1)) = N3.frac (926014171139736434759186214183928217002949906281317422959731662726586811926850814306849432270447255198581967111014610793320428) (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (926014171139736434759186214183928217002949906281317422959731662726586811926850814306849432270447255198581967111014610793320428 : Int) * 925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 = (926014171139736434759186214183928217002949906281317422959731662726586811926850814306849432270447255198581967111014610793320428 : Int) * 925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P06LogY ^ 2) * q11EdgeS002G037082P06LogH1)) = q11EdgeS002G037082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 0 5 q11EdgeS002G037082P06LogH1 q11EdgeS002G037082P06LogH0 q11EdgeS002G037082P06LogH1_exact hBridge32
theorem q11EdgeS002G037082P06LogP0_exact : (q11EdgeS002G037082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P06LogP0 := by
  have hBridge1 : q11EdgeS002G037082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082P06LogP1_exact : (q11EdgeS002G037082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P06LogP1 := by
  have hBridge1 : q11EdgeS002G037082P06LogP1 = N3.frac (430142424514487802441) (4744918484991395463584329) := rfl
  have hBridge2 : q11EdgeS002G037082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt4 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge8 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge10 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (430142424514487802441 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 1 * 4744918484991395463584329 := rfl
  have hBridge15 : (q11EdgeS002G037082P06LogP0 * (q11EdgeS002G037082P06LogY ^ 2)) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (430142424514487802441 : Int) * 4744918484991395463584329 = (430142424514487802441 : Int) * 4744918484991395463584329 := rfl
  have hBridge19 : (q11EdgeS002G037082P06LogP0 * (q11EdgeS002G037082P06LogY ^ 2)) = q11EdgeS002G037082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 0 q11EdgeS002G037082P06LogP0 q11EdgeS002G037082P06LogP1 q11EdgeS002G037082P06LogP0_exact hBridge19
theorem q11EdgeS002G037082P06LogP2_exact : (q11EdgeS002G037082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P06LogP2 := by
  have hBridge1 : q11EdgeS002G037082P06LogP2 = N3.frac (185022505367201837185507412828569445558481) (22514251429213039577212928094890058608340094380241) := rfl
  have hBridge2 : q11EdgeS002G037082P06LogP1 = N3.frac (430142424514487802441) (4744918484991395463584329) := rfl
  have hBridge3 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt4 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge8 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge10 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge9.trans hBridge8
  have hInt11 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22514251429213039577212928094890058608340094380241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (430142424514487802441 : Int) * (430142424514487802441 : Int) * (22514251429213039577212928094890058608340094380241 : Int) = (185022505367201837185507412828569445558481 : Int) * 4744918484991395463584329 * 4744918484991395463584329 := rfl
  have hBridge15 : (q11EdgeS002G037082P06LogP1 * (q11EdgeS002G037082P06LogY ^ 2)) = N3.frac (185022505367201837185507412828569445558481) (22514251429213039577212928094890058608340094380241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22514251429213039577212928094890058608340094380241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22514251429213039577212928094890058608340094380241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185022505367201837185507412828569445558481 : Int) * 22514251429213039577212928094890058608340094380241 = (185022505367201837185507412828569445558481 : Int) * 22514251429213039577212928094890058608340094380241 := rfl
  have hBridge19 : (q11EdgeS002G037082P06LogP1 * (q11EdgeS002G037082P06LogY ^ 2)) = q11EdgeS002G037082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 1 q11EdgeS002G037082P06LogP1 q11EdgeS002G037082P06LogP2 q11EdgeS002G037082P06LogP1_exact hBridge19
theorem q11EdgeS002G037082P06LogP3_exact : (q11EdgeS002G037082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P06LogP3 := by
  have hBridge1 : q11EdgeS002G037082P06LogP3 = N3.frac (79586029048393030532727297194919143044547117005084677640052121) (106828287782216895796659970841875706339888721031981521860759483255694843289) := rfl
  have hBridge2 : q11EdgeS002G037082P06LogP2 = N3.frac (185022505367201837185507412828569445558481) (22514251429213039577212928094890058608340094380241) := rfl
  have hBridge3 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt4 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge8 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge10 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge9.trans hBridge8
  have hInt11 : (22514251429213039577212928094890058608340094380241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106828287782216895796659970841875706339888721031981521860759483255694843289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185022505367201837185507412828569445558481 : Int) * (430142424514487802441 : Int) * (106828287782216895796659970841875706339888721031981521860759483255694843289 : Int) = (79586029048393030532727297194919143044547117005084677640052121 : Int) * 22514251429213039577212928094890058608340094380241 * 4744918484991395463584329 := rfl
  have hBridge15 : (q11EdgeS002G037082P06LogP2 * (q11EdgeS002G037082P06LogY ^ 2)) = N3.frac (79586029048393030532727297194919143044547117005084677640052121) (106828287782216895796659970841875706339888721031981521860759483255694843289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106828287782216895796659970841875706339888721031981521860759483255694843289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106828287782216895796659970841875706339888721031981521860759483255694843289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79586029048393030532727297194919143044547117005084677640052121 : Int) * 106828287782216895796659970841875706339888721031981521860759483255694843289 = (79586029048393030532727297194919143044547117005084677640052121 : Int) * 106828287782216895796659970841875706339888721031981521860759483255694843289 := rfl
  have hBridge19 : (q11EdgeS002G037082P06LogP2 * (q11EdgeS002G037082P06LogY ^ 2)) = q11EdgeS002G037082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 2 q11EdgeS002G037082P06LogP2 q11EdgeS002G037082P06LogP3 q11EdgeS002G037082P06LogP2_exact hBridge19
theorem q11EdgeS002G037082P06LogP4_exact : (q11EdgeS002G037082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P06LogP4 := by
  have hBridge1 : q11EdgeS002G037082P06LogP4 = N3.frac (34233327492356232648166651667634003337331690426450719961378736035432609737991027361) (506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081) := rfl
  have hBridge2 : q11EdgeS002G037082P06LogP3 = N3.frac (79586029048393030532727297194919143044547117005084677640052121) (106828287782216895796659970841875706339888721031981521860759483255694843289) := rfl
  have hBridge3 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt4 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge8 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge10 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge9.trans hBridge8
  have hInt11 : (106828287782216895796659970841875706339888721031981521860759483255694843289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79586029048393030532727297194919143044547117005084677640052121 : Int) * (430142424514487802441 : Int) * (506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081 : Int) = (34233327492356232648166651667634003337331690426450719961378736035432609737991027361 : Int) * 106828287782216895796659970841875706339888721031981521860759483255694843289 * 4744918484991395463584329 := rfl
  have hBridge15 : (q11EdgeS002G037082P06LogP3 * (q11EdgeS002G037082P06LogY ^ 2)) = N3.frac (34233327492356232648166651667634003337331690426450719961378736035432609737991027361) (506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34233327492356232648166651667634003337331690426450719961378736035432609737991027361 : Int) * 506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081 = (34233327492356232648166651667634003337331690426450719961378736035432609737991027361 : Int) * 506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081 := rfl
  have hBridge19 : (q11EdgeS002G037082P06LogP3 * (q11EdgeS002G037082P06LogY ^ 2)) = q11EdgeS002G037082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 3 q11EdgeS002G037082P06LogP3 q11EdgeS002G037082P06LogP4 q11EdgeS002G037082P06LogP3_exact hBridge19
theorem q11EdgeS002G037082P06LogP5_exact : (q11EdgeS002G037082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P06LogP5 := by
  have hBridge1 : q11EdgeS002G037082P06LogP5 = N3.frac (14725206486760580814575770064564731084366089314962147824944984952649170936721405494159443521136793588201) (2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649) := rfl
  have hBridge2 : q11EdgeS002G037082P06LogP4 = N3.frac (34233327492356232648166651667634003337331690426450719961378736035432609737991027361) (506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081) := rfl
  have hBridge3 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt4 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge8 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge10 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge9.trans hBridge8
  have hInt11 : (506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34233327492356232648166651667634003337331690426450719961378736035432609737991027361 : Int) * (430142424514487802441 : Int) * (2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649 : Int) = (14725206486760580814575770064564731084366089314962147824944984952649170936721405494159443521136793588201 : Int) * 506891517417821395252444830256764562393008368705117081789427741522723960306755518516527509891218081 * 4744918484991395463584329 := rfl
  have hBridge15 : (q11EdgeS002G037082P06LogP4 * (q11EdgeS002G037082P06LogY ^ 2)) = N3.frac (14725206486760580814575770064564731084366089314962147824944984952649170936721405494159443521136793588201) (2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14725206486760580814575770064564731084366089314962147824944984952649170936721405494159443521136793588201 : Int) * 2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649 = (14725206486760580814575770064564731084366089314962147824944984952649170936721405494159443521136793588201 : Int) * 2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649 := rfl
  have hBridge19 : (q11EdgeS002G037082P06LogP4 * (q11EdgeS002G037082P06LogY ^ 2)) = q11EdgeS002G037082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 4 q11EdgeS002G037082P06LogP4 q11EdgeS002G037082P06LogP5 q11EdgeS002G037082P06LogP4_exact hBridge19
theorem q11EdgeS002G037082P06LogP6_exact : (q11EdgeS002G037082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P06LogP6 := by
  have hBridge1 : q11EdgeS002G037082P06LogP6 = N3.frac (6333936019691659265092925651434383575740599342127949996864170029729372878323980368419022260807831387273560006566551596598641) (11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521) := rfl
  have hBridge2 : q11EdgeS002G037082P06LogP5 = N3.frac (14725206486760580814575770064564731084366089314962147824944984952649170936721405494159443521136793588201) (2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649) := rfl
  have hBridge3 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hInt4 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge8 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge10 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge9.trans hBridge8
  have hInt11 : (2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14725206486760580814575770064564731084366089314962147824944984952649170936721405494159443521136793588201 : Int) * (430142424514487802441 : Int) * (11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521 : Int) = (6333936019691659265092925651434383575740599342127949996864170029729372878323980368419022260807831387273560006566551596598641 : Int) * 2405158930881158640241400341354406340575584028470311086400623933380478168886106338303816919486917511011994436374192073052649 * 4744918484991395463584329 := rfl
  have hBridge15 : (q11EdgeS002G037082P06LogP5 * (q11EdgeS002G037082P06LogY ^ 2)) = N3.frac (6333936019691659265092925651434383575740599342127949996864170029729372878323980368419022260807831387273560006566551596598641) (11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6333936019691659265092925651434383575740599342127949996864170029729372878323980368419022260807831387273560006566551596598641 : Int) * 11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521 = (6333936019691659265092925651434383575740599342127949996864170029729372878323980368419022260807831387273560006566551596598641 : Int) * 11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521 := rfl
  have hBridge19 : (q11EdgeS002G037082P06LogP5 * (q11EdgeS002G037082P06LogY ^ 2)) = q11EdgeS002G037082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06LogY ^ 2) 5 q11EdgeS002G037082P06LogP5 q11EdgeS002G037082P06LogP6 q11EdgeS002G037082P06LogP5_exact hBridge19
def q11EdgeS002G037082P06LogPositive : QI := ⟨((741185408309 : Rat) / 1099511627776), ((741185408311 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082P06LogPositive_exact : logPos q11EdgeS002G037082P06LogArgument q11EdgeS002G037082P06LogK = q11EdgeS002G037082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082P06LogArgument q11EdgeS002G037082P06LogK q11EdgeS002G037082P06LogDown q11EdgeS002G037082P06LogUp q11EdgeS002G037082P06LogY q11EdgeS002G037082P06LogH0 q11EdgeS002G037082P06LogP6 q11EdgeS002G037082P06LogPositive
    q11EdgeS002G037082P06LogDown_exact q11EdgeS002G037082P06LogUp_exact q11EdgeS002G037082P06LogY_exact q11EdgeS002G037082P06LogH0_exact q11EdgeS002G037082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P06LogDown = N3.frac (1078771752547) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082P06LogUp = N3.frac (269692938137) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G037082P06LogY = N3.frac (-20739875229) (2178283380323) := rfl
  have hBridge7 : q11EdgeS002G037082P06LogH0 = N3.frac (926014171139736434759186214183928217002949906281317422959731662726586811926850814306849432270447255198581967111014610793320428) (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865) := rfl
  have hBridge8 : q11EdgeS002G037082P06LogP6 = N3.frac (6333936019691659265092925651434383575740599342127949996864170029729372878323980368419022260807831387273560006566551596598641) (11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1078771752547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078771752546 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2178283380323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2178283380322 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-20739875229 : Int) * 1 < (0 : Int) * 2178283380323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20739875228 rfl
  have hBridge16 : q11EdgeS002G037082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G037082P06LogY) = N3.frac (20739875229) (2178283380323) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-20739875229) (2178283380323))
  have hInt18 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-20739875229 : Int) * (926014171139736434759186214183928217002949906281317422959731662726586811926850814306849432270447255198581967111014610793320428 : Int) * (2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395 : Int) = (-19205418369723986380850820743751541277733617381211766725928654576270120420399774963621105345378562256844111615611824619449462383336878012 : Int) * 2178283380323 * 925986188389246076492939131421446441121599850961069768264240214351484095021150940246969514002463241739617858004063948125269865 := rfl
  have hBridge22 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogH0) = N3.frac (-19205418369723986380850820743751541277733617381211766725928654576270120420399774963621105345378562256844111615611824619449462383336878012) (2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-19205418369723986380850820743751541277733617381211766725928654576270120420399774963621105345378562256844111615611824619449462383336878012 : Int) * (2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395 : Int) = (-38410836739447972761701641487503082555467234762423533451857309152540240840799549927242210690757124513688223231223649238898924766673756024 : Int) * 1 * 2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogH0)) = N3.frac (-38410836739447972761701641487503082555467234762423533451857309152540240840799549927242210690757124513688223231223649238898924766673756024) (2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24859186543968450483836338693943325095677713937656186548755614927503676380977251175794064889483766374301975091255380040618745865499377754053403190765589373999283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20739875229 : Int) * (6333936019691659265092925651434383575740599342127949996864170029729372878323980368419022260807831387273560006566551596598641 : Int) * (24859186543968450483836338693943325095677713937656186548755614927503676380977251175794064889483766374301975091255380040618745865499377754053403190765589373999283 : Int) = (131365042756873900210009113101322660241386901625413166288513827677228414132855951479655973679327919718123613026834700798246555130963789 : Int) * 2178283380323 * 11412283070480151692692642082777862310522914796952307036075361211658023443034170147179853124502411534300783291876480753088536433791172058586268337521 := rfl
  have hBridge32 : ((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) = N3.frac (131365042756873900210009113101322660241386901625413166288513827677228414132855951479655973679327919718123613026834700798246555130963789) (24859186543968450483836338693943325095677713937656186548755614927503676380977251175794064889483766374301975091255380040618745865499377754053403190765589373999283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2178283380323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-20739875229 : Int) * (-20739875229 : Int) * (4744918484991395463584329 : Int) = (430142424514487802441 : Int) * 2178283380323 * 2178283380323 := rfl
  have hBridge37 : (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) = N3.frac (430142424514487802441) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G037082P06LogY ^ 2) = (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogY) := pow_two q11EdgeS002G037082P06LogY
  have hBridge39 : (q11EdgeS002G037082P06LogY ^ 2) = N3.frac (430142424514487802441) (4744918484991395463584329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4744918484991395463584329 - (430142424514487802441 : Int) * 1) * (4744918484991395463584329 : Int) = (4744488342566880975781888 : Int) * 1 * 4744918484991395463584329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2)) = N3.frac (4744488342566880975781888) (4744918484991395463584329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24859186543968450483836338693943325095677713937656186548755614927503676380977251175794064889483766374301975091255380040618745865499377754053403190765589373999283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4744918484991395463584329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24856932977167397228013394171598982018784852416105754999815661028951721875990115174094275139912156458172883527217253240585615927829187370364693204486811367243776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4744488342566880975781888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (131365042756873900210009113101322660241386901625413166288513827677228414132855951479655973679327919718123613026834700798246555130963789 : Int) * 4744918484991395463584329 * (24856932977167397228013394171598982018784852416105754999815661028951721875990115174094275139912156458172883527217253240585615927829187370364693204486811367243776 : Int) = (131365042756873900210009113101322660241386901625413166288513827677228414132855951479655973679327919718123613026834700798246555130963789 : Int) * 24859186543968450483836338693943325095677713937656186548755614927503676380977251175794064889483766374301975091255380040618745865499377754053403190765589373999283 * (4744488342566880975781888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) / ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2))) = N3.frac (131365042756873900210009113101322660241386901625413166288513827677228414132855951479655973679327919718123613026834700798246555130963789) (24856932977167397228013394171598982018784852416105754999815661028951721875990115174094275139912156458172883527217253240585615927829187370364693204486811367243776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24856932977167397228013394171598982018784852416105754999815661028951721875990115174094275139912156458172883527217253240585615927829187370364693204486811367243776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12428466488583698614006697085799491009392426208052877499907830514475860937995057587047137569956078229086441763608626620292807963914593685182346602243405683621888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (131365042756873900210009113101322660241386901625413166288513827677228414132855951479655973679327919718123613026834700798246555130963789 : Int) * (12428466488583698614006697085799491009392426208052877499907830514475860937995057587047137569956078229086441763608626620292807963914593685182346602243405683621888 : Int) = (131365042756873900210009113101322660241386901625413166288513827677228414132855951479655973679327919718123613026834700798246555130963789 : Int) * 1 * 24856932977167397228013394171598982018784852416105754999815661028951721875990115174094275139912156458172883527217253240585615927829187370364693204486811367243776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) / ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2)))) = N3.frac (131365042756873900210009113101322660241386901625413166288513827677228414132855951479655973679327919718123613026834700798246555130963789) (12428466488583698614006697085799491009392426208052877499907830514475860937995057587047137569956078229086441763608626620292807963914593685182346602243405683621888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G037082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G037082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G037082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G037082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((269692938137 : Int) * 1099511627776 - (1078771752547 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G037082P06LogUp - q11EdgeS002G037082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078771752547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1078771752547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1078771752547 : Int) = (1 : Int) * 1099511627776 * (1078771752547 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G037082P06LogUp - q11EdgeS002G037082P06LogDown) / q11EdgeS002G037082P06LogDown) = N3.frac (1) (1078771752547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12428466488583698614006697085799491009392426208052877499907830514475860937995057587047137569956078229086441763608626620292807963914593685182346602243405683621888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-38410836739447972761701641487503082555467234762423533451857309152540240840799549927242210690757124513688223231223649238898924766673756024 : Int) * 12428466488583698614006697085799491009392426208052877499907830514475860937995057587047137569956078229086441763608626620292807963914593685182346602243405683621888 - (131365042756873900210009113101322660241386901625413166288513827677228414132855951479655973679327919718123613026834700798246555130963789 : Int) * 2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395) * (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 : Int) = (-91119883569275285447442071674132601189309298107121124991519059324843561310029013968761790385665574329381106871712297347121837318210381645113877833804851996105421 : Int) * 2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395 * 12428466488583698614006697085799491009392426208052877499907830514475860937995057587047137569956078229086441763608626620292807963914593685182346602243405683621888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) / ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2))))) = N3.frac (-91119883569275285447442071674132601189309298107121124991519059324843561310029013968761790385665574329381106871712297347121837318210381645113877833804851996105421) (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G037082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-91119883569275285447442071674132601189309298107121124991519059324843561310029013968761790385665574329381106871712297347121837318210381645113877833804851996105421 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880) * (456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000 : Int) = (307613503546739879536112025463041999325756353832990479406551691460800040831213241131656209695746482859164597316541101242866872459181783002956025513711633166804313183369777381571 : Int) * 4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) / ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2))))) + ((q11EdgeS002G037082P06LogK : Rat) * L2.lo)) = N3.frac (307613503546739879536112025463041999325756353832990479406551691460800040831213241131656209695746482859164597316541101242866872459181783002956025513711633166804313183369777381571) (456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12428466488583698614006697085799491009392426208052877499907830514475860937995057587047137569956078229086441763608626620292807963914593685182346602243405683621888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-38410836739447972761701641487503082555467234762423533451857309152540240840799549927242210690757124513688223231223649238898924766673756024 : Int) * 12428466488583698614006697085799491009392426208052877499907830514475860937995057587047137569956078229086441763608626620292807963914593685182346602243405683621888 + (131365042756873900210009113101322660241386901625413166288513827677228414132855951479655973679327919718123613026834700798246555130963789 : Int) * 2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395) * (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 : Int) = (-91119883569275285447441970523049678396406136400104036973070673456929309741890971813114478919786692030298467536612564264623654363028350982394263183957401153987891 : Int) * 2017060324576937238004504480034191897704456714841252055090871442398824871754443204303178541418014111565127494723349038793770160188805866395 * 12428466488583698614006697085799491009392426208052877499907830514475860937995057587047137569956078229086441763608626620292807963914593685182346602243405683621888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) / ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2))))) = N3.frac (-91119883569275285447441970523049678396406136400104036973070673456929309741890971813114478919786692030298467536612564264623654363028350982394263183957401153987891) (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1078771752547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-91119883569275285447441970523049678396406136400104036973070673456929309741890971813114478919786692030298467536612564264623654363028350982394263183957401153987891 : Int) * 1078771752547 + (1 : Int) * 4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880) * (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 : Int) = (-91119883564839722885846020200835833894680778748940481612460996447875571167430401899249914334738833698527919274499940667103169658151664581599842764650152300012851 : Int) * 4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 * 1078771752547 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) / ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2))))) + ((q11EdgeS002G037082P06LogUp - q11EdgeS002G037082P06LogDown) / q11EdgeS002G037082P06LogDown)) = N3.frac (-91119883564839722885846020200835833894680778748940481612460996447875571167430401899249914334738833698527919274499940667103169658151664581599842764650152300012851) (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G037082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-91119883564839722885846020200835833894680778748940481612460996447875571167430401899249914334738833698527919274499940667103169658151664581599842764650152300012851 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880) * (456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000 : Int) = (307613503547162887745949081725191952334505466699984712291690598604113291180264061178804445256359622755735407211259790856039112500823784947719854376403685842517639965774077230909 : Int) * 4784959598104723966392578378032804038616084090100357837464514748073206461128097171013147964433090118198280078989321248812731066107118568795203441863711188194426880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) / ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2))))) + ((q11EdgeS002G037082P06LogUp - q11EdgeS002G037082P06LogDown) / q11EdgeS002G037082P06LogDown)) + ((q11EdgeS002G037082P06LogK : Rat) * L2.hi)) = N3.frac (307613503547162887745949081725191952334505466699984712291690598604113291180264061178804445256359622755735407211259790856039112500823784947719854376403685842517639965774077230909) (456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (741185408309 : Int) * 456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000 ≤ (307613503546739879536112025463041999325756353832990479406551691460800040831213241131656209695746482859164597316541101242866872459181783002956025513711633166804313183369777381571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151789720931386350133573504939450730271896092037604286638763883253806671487077486692996262975093584763256173457756295545852887351025490679893285512237548112600301733877274116096 rfl
  have hInt115 : (307613503546739879536112025463041999325756353832990479406551691460800040831213241131656209695746482859164597316541101242866872459181783002956025513711633166804313183369777381571 : Int) * 1099511627776 < ((741185408309 : Int)+1) * 456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304539586444018386041255823409930148044609730153668242721484181557251989127708391585082575796067505915748503264705523989662999538157417263374864995089644975399698266122725883903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) / ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2))))) + ((q11EdgeS002G037082P06LogK : Rat) * L2.lo))) = N3.frac (741185408309) 1099511627776 := root129_rdn_cert (741185408309 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((741185408311 : Int)-1) * 456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000 < (307613503547162887745949081725191952334505466699984712291690598604113291180264061178804445256359622755735407211259790856039112500823784947719854376403685842517639965774077230909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160562858916535120479333186641715709940165453789840390292581823597015337459901156430958784496911961873045098924007895252340582600477695441454769897206547482168584021093210128383 rfl
  have hInt119 : (307613503547162887745949081725191952334505466699984712291690598604113291180264061178804445256359622755735407211259790856039112500823784947719854376403685842517639965774077230909 : Int) * 1099511627776 ≤ (741185408311 : Int) * 456329307375404736174829328349380878316505822191272529360248064811058660614785878278078838771161090679004676722461819535515886889182907943268150507327193088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295766448458869615695496141707665168376340368401432139067666241214043323154884721847120054274249128805959577798453924283175304288705212501813380610120645605831415978906789871616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) / ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2))))) + ((q11EdgeS002G037082P06LogUp - q11EdgeS002G037082P06LogDown) / q11EdgeS002G037082P06LogDown)) + ((q11EdgeS002G037082P06LogK : Rat) * L2.hi))) = N3.frac (741185408311) 1099511627776 := root129_rup_cert (741185408311 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G037082P06LogPositive.lo = N3.frac (741185408309) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G037082P06LogPositive.hi = N3.frac (741185408311) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (741185408309 : Int) * 1099511627776 = (741185408309 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) / ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2))))) + ((q11EdgeS002G037082P06LogK : Rat) * L2.lo))) = q11EdgeS002G037082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (741185408311 : Int) * 1099511627776 = (741185408311 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G037082P06LogY * q11EdgeS002G037082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P06LogY) * q11EdgeS002G037082P06LogP6) / ((1 : Rat) - (q11EdgeS002G037082P06LogY ^ 2))))) + ((q11EdgeS002G037082P06LogUp - q11EdgeS002G037082P06LogDown) / q11EdgeS002G037082P06LogDown)) + ((q11EdgeS002G037082P06LogK : Rat) * L2.hi))) = q11EdgeS002G037082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G037082P06LogValue : QI := ⟨((741185408309 : Rat) / 1099511627776), ((741185408311 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082P06LogValue_exact : logI q11EdgeS002G037082P06LogArgument = q11EdgeS002G037082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082P06LogArgument q11EdgeS002G037082P06LogK q11EdgeS002G037082P06LogPositive q11EdgeS002G037082P06LogValue q11EdgeS002G037082P06LogK_exact q11EdgeS002G037082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P06LogArgument = N3.frac (49861331666073777557402091607228203799623601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (49861331666073777557402091607228203799623601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49861331666073777557402091607228203799623600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P06LogPositive.lo = N3.frac (741185408309) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G037082P06LogPositive.hi = N3.frac (741185408311) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G037082P06LogValue.lo = N3.frac (741185408309) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G037082P06LogValue.hi = N3.frac (741185408311) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (741185408309 : Int) * 1099511627776 = (741185408309 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G037082P06LogPositive.lo = q11EdgeS002G037082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (741185408311 : Int) * 1099511627776 = (741185408311 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G037082P06LogPositive.hi = q11EdgeS002G037082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082P06AtanMagnitude : Rat := ((6985037096791063339449 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082P06AtanReduced : Rat := ((1034692428950000000000 : Rat) / 6985037096791063339449)
def q11EdgeS002G037082P06AtanRatio : Rat := ((-2846267380991063339449 : Rat) / 28974840816114253357796)
def q11EdgeS002G037082P06AtanDown : Rat := ((-54003818365 : Rat) / 549755813888)
def q11EdgeS002G037082P06AtanUp : Rat := ((-108007636729 : Rat) / 1099511627776)
def q11EdgeS002G037082P06AtanIndex : Nat := 1
theorem q11EdgeS002G037082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082P06AtanArgument = q11EdgeS002G037082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082P06AtanArgument = N3.frac (6985037096791063339449) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (6985037096791063339449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6985037096791063339449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082P06AtanMagnitude = N3.frac (6985037096791063339449) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6985037096791063339449 : Int) * 1034692428950000000000 = (6985037096791063339449 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082P06AtanArgument = q11EdgeS002G037082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082P06AtanMagnitude = q11EdgeS002G037082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G037082P06AtanMagnitude = N3.frac (6985037096791063339449) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (6985037096791063339449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5950344667841063339448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6985037096791063339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6985037096791063339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (6985037096791063339449 : Int) = (1034692428950000000000 : Int) * 1 * (6985037096791063339449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082P06AtanMagnitude) = N3.frac (1034692428950000000000) (6985037096791063339449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082P06AtanReduced = N3.frac (1034692428950000000000) (6985037096791063339449) := rfl
  have hInt14 : (6985037096791063339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6985037096791063339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 6985037096791063339449 = (1034692428950000000000 : Int) * 6985037096791063339449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082P06AtanMagnitude) = q11EdgeS002G037082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082P06AtanIndex_exact : atIdx q11EdgeS002G037082P06AtanReduced = q11EdgeS002G037082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G037082P06AtanReduced = N3.frac (1034692428950000000000) (6985037096791063339449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6985037096791063339449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6985037096791063339448 rfl
  have hInt12 : (1 : Int) * 6985037096791063339449 ≤ (1034692428950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1292502334808936660551 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G037082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6985037096791063339449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6985037096791063339448 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1034692428950000000000 : Int) * 8 < (3 : Int) * 6985037096791063339449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12677571858773190018346 rfl
  have hBridge25 : q11EdgeS002G037082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G037082P06AtanIndex]
theorem q11EdgeS002G037082P06AtanRatio_exact : (q11EdgeS002G037082P06AtanReduced - (q11EdgeS002G037082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082P06AtanReduced * ((q11EdgeS002G037082P06AtanIndex : Rat) / 4)) = q11EdgeS002G037082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G037082P06AtanReduced = N3.frac (1034692428950000000000) (6985037096791063339449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G037082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G037082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G037082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6985037096791063339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27940148387164253357796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 4 - (1 : Int) * 6985037096791063339449) * (27940148387164253357796 : Int) = (-2846267380991063339449 : Int) * 6985037096791063339449 * 4 := rfl
  have hBridge16 : (q11EdgeS002G037082P06AtanReduced - ((q11EdgeS002G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2846267380991063339449) (27940148387164253357796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6985037096791063339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6985037096791063339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (1 : Int) * (6985037096791063339449 : Int) = (258673107237500000000 : Int) * 6985037096791063339449 * 4 := rfl
  have hBridge22 : (q11EdgeS002G037082P06AtanReduced * ((q11EdgeS002G037082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (258673107237500000000) (6985037096791063339449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6985037096791063339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6985037096791063339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6985037096791063339449 + (258673107237500000000 : Int) * 1) * (6985037096791063339449 : Int) = (7243710204028563339449 : Int) * 1 * 6985037096791063339449 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082P06AtanReduced * ((q11EdgeS002G037082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7243710204028563339449) (6985037096791063339449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27940148387164253357796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6985037096791063339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28974840816114253357796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7243710204028563339449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2846267380991063339449 : Int) * 6985037096791063339449 * (28974840816114253357796 : Int) = (-2846267380991063339449 : Int) * 27940148387164253357796 * (7243710204028563339449 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P06AtanReduced - ((q11EdgeS002G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P06AtanReduced * ((q11EdgeS002G037082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2846267380991063339449) (28974840816114253357796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082P06AtanRatio = N3.frac (-2846267380991063339449) (28974840816114253357796) := rfl
  have hInt35 : (28974840816114253357796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28974840816114253357796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2846267380991063339449 : Int) * 28974840816114253357796 = (-2846267380991063339449 : Int) * 28974840816114253357796 := rfl
  have hBridge38 : ((q11EdgeS002G037082P06AtanReduced - ((q11EdgeS002G037082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P06AtanReduced * ((q11EdgeS002G037082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082P06AtanDown_exact : rdn q11EdgeS002G037082P06AtanRatio = q11EdgeS002G037082P06AtanDown := by
  have hBridge1 : q11EdgeS002G037082P06AtanRatio = N3.frac (-2846267380991063339449) (28974840816114253357796) := rfl
  have hInt2 : 0 < (28974840816114253357796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-108007636730 : Int) * 28974840816114253357796 ≤ (-2846267380991063339449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17228594377324656511656 rfl
  have hInt4 : (-2846267380991063339449 : Int) * 1099511627776 < ((-108007636730 : Int)+1) * 28974840816114253357796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11746246438789596846139 rfl
  have hBridge5 : (rdn q11EdgeS002G037082P06AtanRatio) = N3.frac (-108007636730) 1099511627776 := root129_rdn_cert (-108007636730 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108007636730 : Int) * 549755813888 = (-54003818365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082P06AtanRatio) = q11EdgeS002G037082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082P06AtanUp_exact : rup q11EdgeS002G037082P06AtanRatio = q11EdgeS002G037082P06AtanUp := by
  have hBridge1 : q11EdgeS002G037082P06AtanRatio = N3.frac (-2846267380991063339449) (28974840816114253357796) := rfl
  have hInt2 : 0 < (28974840816114253357796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-108007636729 : Int)-1) * 28974840816114253357796 < (-2846267380991063339449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17228594377324656511655 rfl
  have hInt4 : (-2846267380991063339449 : Int) * 1099511627776 ≤ (-108007636729 : Int) * 28974840816114253357796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11746246438789596846140 rfl
  have hBridge5 : (rup q11EdgeS002G037082P06AtanRatio) = N3.frac (-108007636729) 1099511627776 := root129_rup_cert (-108007636729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P06AtanUp = N3.frac (-108007636729) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108007636729 : Int) * 1099511627776 = (-108007636729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082P06AtanRatio) = q11EdgeS002G037082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082P06AtanH0 : Rat := ((248852717642168588222845879087809628045009356904943551463059979596260135470563695043163167008964443491996069660074900751 : Rat) / (99 * 2 ^ 390))
def q11EdgeS002G037082P06AtanH1 : Rat := ((273758820506446206614771882319687264048021653656221420118536506278441184813723742816148761506473 : Rat) / (99 * 2 ^ 312))
def q11EdgeS002G037082P06AtanH2 : Rat := ((2714393793928825668506960508209621171205526021354455861297803761928592091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G037082P06AtanH3 : Rat := ((8975706994760013439504973792394608756247456800239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G037082P06AtanH4 : Rat := ((3298298292358231028982959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G037082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P06AtanP1 : Rat := ((2916412397999911273225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G037082P06AtanP2 : Rat := ((8505461275207592876266710894972440601900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G037082P06AtanP3 : Rat := ((24805432713723559225931879051607877520403996845580264298673265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G037082P06AtanP4 : Rat := ((72342871504055971965147846979894057402973775143666193861430268310042349834362375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G037082P06AtanP5 : Rat := ((210981647361343325175414810549357927755695680408297288212468655848816167457393143256134618211000250478515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G037082P06AtanP6 : Rat := ((615309492115066939754970719026058060580871916950553467547018787202258346536963449406274735664049480653008683064969599101806640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G037082P06AtanH6_exact : hsum (-q11EdgeS002G037082P06AtanDown ^ 2) 6 0 = q11EdgeS002G037082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge8 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (-2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082P06AtanH5_exact : hsum (-q11EdgeS002G037082P06AtanDown ^ 2) 5 1 = q11EdgeS002G037082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge8 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (-2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2916412397999911273225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH6)) = q11EdgeS002G037082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P06AtanDown ^ 2) 5 0 q11EdgeS002G037082P06AtanH6 q11EdgeS002G037082P06AtanH5 q11EdgeS002G037082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5b24f46ecf3300d6 : q11EdgeS002G037082P06AtanH4 = N3.frac (3298298292358231028982959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanH4_exact : hsum (-q11EdgeS002G037082P06AtanDown ^ 2) 4 2 = q11EdgeS002G037082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge8 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (-2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P06AtanH4 = N3.frac (3298298292358231028982959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5b24f46ecf3300d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2916412397999911273225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2916412397999911273225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH5) = N3.frac (-2916412397999911273225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2916412397999911273225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3298298292358231028982959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH5)) = N3.frac (3298298292358231028982959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3298298292358231028982959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3298298292358231028982959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH5)) = q11EdgeS002G037082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P06AtanDown ^ 2) 4 1 q11EdgeS002G037082P06AtanH5 q11EdgeS002G037082P06AtanH4 q11EdgeS002G037082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cb4b956da15961d3 : q11EdgeS002G037082P06AtanH3 = N3.frac (8975706994760013439504973792394608756247456800239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanH3_exact : hsum (-q11EdgeS002G037082P06AtanDown ^ 2) 3 3 = q11EdgeS002G037082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge8 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (-2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P06AtanH3 = N3.frac (8975706994760013439504973792394608756247456800239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cb4b956da15961d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P06AtanH4 = N3.frac (3298298292358231028982959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5b24f46ecf3300d6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2916412397999911273225 : Int) * (3298298292358231028982959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9619198032135480982903730005341775410517972775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH4) = N3.frac (-9619198032135480982903730005341775410517972775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9619198032135480982903730005341775410517972775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8975706994760013439504973792394608756247456800239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH4)) = N3.frac (8975706994760013439504973792394608756247456800239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8975706994760013439504973792394608756247456800239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8975706994760013439504973792394608756247456800239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH4)) = q11EdgeS002G037082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P06AtanDown ^ 2) 3 2 q11EdgeS002G037082P06AtanH4 q11EdgeS002G037082P06AtanH3 q11EdgeS002G037082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ae6d09b4cee6b317 : q11EdgeS002G037082P06AtanH2 = N3.frac (2714393793928825668506960508209621171205526021354455861297803761928592091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanH2_exact : hsum (-q11EdgeS002G037082P06AtanDown ^ 2) 2 4 = q11EdgeS002G037082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge8 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (-2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P06AtanH2 = N3.frac (2714393793928825668506960508209621171205526021354455861297803761928592091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae6d09b4cee6b317
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P06AtanH3 = N3.frac (8975706994760013439504973792394608756247456800239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cb4b956da15961d3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2916412397999911273225 : Int) * (8975706994760013439504973792394608756247456800239 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-3739551880047518263440562650416181593022626325003442909311166139185825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH3) = N3.frac (-3739551880047518263440562650416181593022626325003442909311166139185825) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-3739551880047518263440562650416181593022626325003442909311166139185825 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2714393793928825668506960508209621171205526021354455861297803761928592091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH3)) = N3.frac (2714393793928825668506960508209621171205526021354455861297803761928592091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2714393793928825668506960508209621171205526021354455861297803761928592091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2714393793928825668506960508209621171205526021354455861297803761928592091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH3)) = q11EdgeS002G037082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P06AtanDown ^ 2) 2 3 q11EdgeS002G037082P06AtanH3 q11EdgeS002G037082P06AtanH2 q11EdgeS002G037082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_754d9b9af22ec703 : q11EdgeS002G037082P06AtanH1 = N3.frac (273758820506446206614771882319687264048021653656221420118536506278441184813723742816148761506473) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanH1_exact : hsum (-q11EdgeS002G037082P06AtanDown ^ 2) 1 5 = q11EdgeS002G037082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge8 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (-2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P06AtanH1 = N3.frac (273758820506446206614771882319687264048021653656221420118536506278441184813723742816148761506473) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_754d9b9af22ec703
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P06AtanH2 = N3.frac (2714393793928825668506960508209621171205526021354455861297803761928592091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae6d09b4cee6b317
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2916412397999911273225 : Int) * (2714393793928825668506960508209621171205526021354455861297803761928592091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-1583258342733608693961384491231563224983226178815851007449325979891826712686953085248695012695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH2) = N3.frac (-1583258342733608693961384491231563224983226178815851007449325979891826712686953085248695012695) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-1583258342733608693961384491231563224983226178815851007449325979891826712686953085248695012695 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (273758820506446206614771882319687264048021653656221420118536506278441184813723742816148761506473 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH2)) = N3.frac (273758820506446206614771882319687264048021653656221420118536506278441184813723742816148761506473) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (273758820506446206614771882319687264048021653656221420118536506278441184813723742816148761506473 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (273758820506446206614771882319687264048021653656221420118536506278441184813723742816148761506473 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH2)) = q11EdgeS002G037082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P06AtanDown ^ 2) 1 4 q11EdgeS002G037082P06AtanH2 q11EdgeS002G037082P06AtanH1 q11EdgeS002G037082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_08ad420e30022e0f : q11EdgeS002G037082P06AtanH0 = N3.frac (248852717642168588222845879087809628045009356904943551463059979596260135470563695043163167008964443491996069660074900751) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanH0_exact : hsum (-q11EdgeS002G037082P06AtanDown ^ 2) 0 6 = q11EdgeS002G037082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge8 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (-2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P06AtanH0 = N3.frac (248852717642168588222845879087809628045009356904943551463059979596260135470563695043163167008964443491996069660074900751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08ad420e30022e0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P06AtanH1 = N3.frac (273758820506446206614771882319687264048021653656221420118536506278441184813723742816148761506473) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_754d9b9af22ec703
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2916412397999911273225 : Int) * (273758820506446206614771882319687264048021653656221420118536506278441184813723742816148761506473 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-798393618186832066154118986700309023975871112725518625060407413040757673642631390757623981986382008154725286509085425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH1) = N3.frac (-798393618186832066154118986700309023975871112725518625060407413040757673642631390757623981986382008154725286509085425) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-798393618186832066154118986700309023975871112725518625060407413040757673642631390757623981986382008154725286509085425 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (248852717642168588222845879087809628045009356904943551463059979596260135470563695043163167008964443491996069660074900751 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH1)) = N3.frac (248852717642168588222845879087809628045009356904943551463059979596260135470563695043163167008964443491996069660074900751) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (248852717642168588222845879087809628045009356904943551463059979596260135470563695043163167008964443491996069660074900751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (248852717642168588222845879087809628045009356904943551463059979596260135470563695043163167008964443491996069660074900751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P06AtanDown ^ 2)) * q11EdgeS002G037082P06AtanH1)) = q11EdgeS002G037082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P06AtanDown ^ 2) 0 5 q11EdgeS002G037082P06AtanH1 q11EdgeS002G037082P06AtanH0 q11EdgeS002G037082P06AtanH1_exact hBridge33
theorem q11EdgeS002G037082P06AtanP0_exact : (q11EdgeS002G037082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G037082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_52b610a950ced2e4 : q11EdgeS002G037082P06AtanP1 = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanP1_exact : (q11EdgeS002G037082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G037082P06AtanP1 = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_52b610a950ced2e4
  have hBridge2 : q11EdgeS002G037082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge10 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2916412397999911273225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P06AtanP0 * (q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2916412397999911273225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2916412397999911273225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P06AtanP0 * (q11EdgeS002G037082P06AtanDown ^ 2)) = q11EdgeS002G037082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06AtanDown ^ 2) 0 q11EdgeS002G037082P06AtanP0 q11EdgeS002G037082P06AtanP1 q11EdgeS002G037082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f7014c7706409d39 : q11EdgeS002G037082P06AtanP2 = N3.frac (8505461275207592876266710894972440601900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanP2_exact : (q11EdgeS002G037082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G037082P06AtanP2 = N3.frac (8505461275207592876266710894972440601900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f7014c7706409d39
  have hBridge2 : q11EdgeS002G037082P06AtanP1 = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_52b610a950ced2e4
  have hBridge3 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge10 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2916412397999911273225 : Int) * (2916412397999911273225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8505461275207592876266710894972440601900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P06AtanP1 * (q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (8505461275207592876266710894972440601900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8505461275207592876266710894972440601900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8505461275207592876266710894972440601900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P06AtanP1 * (q11EdgeS002G037082P06AtanDown ^ 2)) = q11EdgeS002G037082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06AtanDown ^ 2) 1 q11EdgeS002G037082P06AtanP1 q11EdgeS002G037082P06AtanP2 q11EdgeS002G037082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_adfa1be74788dfb7 : q11EdgeS002G037082P06AtanP3 = N3.frac (24805432713723559225931879051607877520403996845580264298673265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanP3_exact : (q11EdgeS002G037082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G037082P06AtanP3 = N3.frac (24805432713723559225931879051607877520403996845580264298673265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_adfa1be74788dfb7
  have hBridge2 : q11EdgeS002G037082P06AtanP2 = N3.frac (8505461275207592876266710894972440601900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f7014c7706409d39
  have hBridge3 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge10 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8505461275207592876266710894972440601900625 : Int) * (2916412397999911273225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (24805432713723559225931879051607877520403996845580264298673265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P06AtanP2 * (q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (24805432713723559225931879051607877520403996845580264298673265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24805432713723559225931879051607877520403996845580264298673265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (24805432713723559225931879051607877520403996845580264298673265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P06AtanP2 * (q11EdgeS002G037082P06AtanDown ^ 2)) = q11EdgeS002G037082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06AtanDown ^ 2) 2 q11EdgeS002G037082P06AtanP2 q11EdgeS002G037082P06AtanP3 q11EdgeS002G037082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_054b449b4052f7b7 : q11EdgeS002G037082P06AtanP4 = N3.frac (72342871504055971965147846979894057402973775143666193861430268310042349834362375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanP4_exact : (q11EdgeS002G037082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G037082P06AtanP4 = N3.frac (72342871504055971965147846979894057402973775143666193861430268310042349834362375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_054b449b4052f7b7
  have hBridge2 : q11EdgeS002G037082P06AtanP3 = N3.frac (24805432713723559225931879051607877520403996845580264298673265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_adfa1be74788dfb7
  have hBridge3 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge10 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24805432713723559225931879051607877520403996845580264298673265625 : Int) * (2916412397999911273225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (72342871504055971965147846979894057402973775143666193861430268310042349834362375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P06AtanP3 * (q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (72342871504055971965147846979894057402973775143666193861430268310042349834362375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72342871504055971965147846979894057402973775143666193861430268310042349834362375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (72342871504055971965147846979894057402973775143666193861430268310042349834362375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P06AtanP3 * (q11EdgeS002G037082P06AtanDown ^ 2)) = q11EdgeS002G037082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06AtanDown ^ 2) 3 q11EdgeS002G037082P06AtanP3 q11EdgeS002G037082P06AtanP4 q11EdgeS002G037082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_63a4317fe4f0821f : q11EdgeS002G037082P06AtanP5 = N3.frac (210981647361343325175414810549357927755695680408297288212468655848816167457393143256134618211000250478515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanP5_exact : (q11EdgeS002G037082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G037082P06AtanP5 = N3.frac (210981647361343325175414810549357927755695680408297288212468655848816167457393143256134618211000250478515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_63a4317fe4f0821f
  have hBridge2 : q11EdgeS002G037082P06AtanP4 = N3.frac (72342871504055971965147846979894057402973775143666193861430268310042349834362375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_054b449b4052f7b7
  have hBridge3 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge10 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72342871504055971965147846979894057402973775143666193861430268310042349834362375390625 : Int) * (2916412397999911273225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (210981647361343325175414810549357927755695680408297288212468655848816167457393143256134618211000250478515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P06AtanP4 * (q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (210981647361343325175414810549357927755695680408297288212468655848816167457393143256134618211000250478515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210981647361343325175414810549357927755695680408297288212468655848816167457393143256134618211000250478515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (210981647361343325175414810549357927755695680408297288212468655848816167457393143256134618211000250478515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P06AtanP4 * (q11EdgeS002G037082P06AtanDown ^ 2)) = q11EdgeS002G037082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06AtanDown ^ 2) 4 q11EdgeS002G037082P06AtanP4 q11EdgeS002G037082P06AtanP5 q11EdgeS002G037082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e87200265752e51a : q11EdgeS002G037082P06AtanP6 = N3.frac (615309492115066939754970719026058060580871916950553467547018787202258346536963449406274735664049480653008683064969599101806640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanP6_exact : (q11EdgeS002G037082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G037082P06AtanP6 = N3.frac (615309492115066939754970719026058060580871916950553467547018787202258346536963449406274735664049480653008683064969599101806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e87200265752e51a
  have hBridge2 : q11EdgeS002G037082P06AtanP5 = N3.frac (210981647361343325175414810549357927755695680408297288212468655848816167457393143256134618211000250478515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_63a4317fe4f0821f
  have hBridge3 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54003818365 : Int) * (-54003818365 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2916412397999911273225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P06AtanDown ^ 2) = (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanDown) := pow_two q11EdgeS002G037082P06AtanDown
  have hBridge10 : (q11EdgeS002G037082P06AtanDown ^ 2) = N3.frac (2916412397999911273225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210981647361343325175414810549357927755695680408297288212468655848816167457393143256134618211000250478515625 : Int) * (2916412397999911273225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (615309492115066939754970719026058060580871916950553467547018787202258346536963449406274735664049480653008683064969599101806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P06AtanP5 * (q11EdgeS002G037082P06AtanDown ^ 2)) = N3.frac (615309492115066939754970719026058060580871916950553467547018787202258346536963449406274735664049480653008683064969599101806640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (615309492115066939754970719026058060580871916950553467547018787202258346536963449406274735664049480653008683064969599101806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (615309492115066939754970719026058060580871916950553467547018787202258346536963449406274735664049480653008683064969599101806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P06AtanP5 * (q11EdgeS002G037082P06AtanDown ^ 2)) = q11EdgeS002G037082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P06AtanDown ^ 2) 5 q11EdgeS002G037082P06AtanP5 q11EdgeS002G037082P06AtanP6 q11EdgeS002G037082P06AtanP5_exact hBridge19
def q11EdgeS002G037082P06AtanSeries : QI := ⟨((-52801938860180603538692692637909514181024201713970594387525079092284037836814215513967733941831835725691710383155905782833110057450673854798594904102791655 : Rat) / (1287 * 2 ^ 507)), ((-52801938859683583463672246775748633267114286591385525906749220364962741763651015004139231678120748697785477675225273360241715253044605304747370128322860569 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS002G037082P06AtanShifted : QI := ⟨((37813972354639310078937587806812113353009377002210223635113306951108566916249126056796959108203850018671116671774099831877399558950276687296037831927692191904942474634221 : Rat) / (613689422607421875 * 2 ^ 507)), ((37813972354876307719594505575541150908754931334170067856540738160441603680147899003849853537353538721661044665448107589567930212903325403729931800380440031937551582911507 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G037082P06AtanPositive : QI := ⟨((366088318703656353587132765418205334459015590672176307664660823060830319349021702918035713351944162022735523868275614062396167433925150032359349937527884189314626844337133 : Rat) / (613689422607421875 * 2 ^ 507)), ((366088318703893351229075344109896510255333342007254169497447756929238497831690311067340720878009382998715798727435290353489161211191238852366505200284390116767778498698259 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G037082P06AtanValue : QI := ⟨((1565414161769 : Rat) / 1099511627776), ((1565414161771 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_709875caa7beb824 : q11EdgeS002G037082P06AtanSeries.lo = N3.frac (-52801938860180603538692692637909514181024201713970594387525079092284037836814215513967733941831835725691710383155905782833110057450673854798594904102791655) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88e91bf093b7f0a0 : q11EdgeS002G037082P06AtanSeries.hi = N3.frac (-52801938859683583463672246775748633267114286591385525906749220364962741763651015004139231678120748697785477675225273360241715253044605304747370128322860569) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanSeries_exact : atser q11EdgeS002G037082P06AtanRatio = q11EdgeS002G037082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082P06AtanRatio q11EdgeS002G037082P06AtanDown q11EdgeS002G037082P06AtanUp q11EdgeS002G037082P06AtanH0 q11EdgeS002G037082P06AtanP6 q11EdgeS002G037082P06AtanSeries
    q11EdgeS002G037082P06AtanDown_exact q11EdgeS002G037082P06AtanUp_exact q11EdgeS002G037082P06AtanH0_exact q11EdgeS002G037082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P06AtanDown = N3.frac (-54003818365) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G037082P06AtanUp = N3.frac (-108007636729) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082P06AtanH0 = N3.frac (248852717642168588222845879087809628045009356904943551463059979596260135470563695043163167008964443491996069660074900751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_08ad420e30022e0f
  have hBridge7 : q11EdgeS002G037082P06AtanP6 = N3.frac (615309492115066939754970719026058060580871916950553467547018787202258346536963449406274735664049480653008683064969599101806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e87200265752e51a
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-54003818365 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54003818364 rfl
  have hBridge11 : q11EdgeS002G037082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-54003818365 : Int) * (248852717642168588222845879087809628045009356904943551463059979596260135470563695043163167008964443491996069660074900751 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (-13438996963184303503095046997646823038640895355020030123789121145217038389242615591274234506210276133085062077216572232452406092115 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanH0) = N3.frac (-13438996963184303503095046997646823038640895355020030123789121145217038389242615591274234506210276133085062077216572232452406092115) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G037082P06AtanDown) = N3.frac (54003818365) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-54003818365) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (54003818365 : Int) * (615309492115066939754970719026058060580871916950553467547018787202258346536963449406274735664049480653008683064969599101806640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (33229062050442474694343836316176689205553573396327054147630124681313346264187400880380327916089715813557662511008469724140832963663330078125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G037082P06AtanDown) * q11EdgeS002G037082P06AtanP6) = N3.frac (33229062050442474694343836316176689205553573396327054147630124681313346264187400880380327916089715813557662511008469724140832963663330078125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33229062050442474694343836316176689205553573396327054147630124681313346264187400880380327916089715813557662511008469724140832963663330078125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (33229062050442474694343836316176689205553573396327054147630124681313346264187400880380327916089715813557662511008469724140832963663330078125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G037082P06AtanDown) * q11EdgeS002G037082P06AtanP6) / (13 : Rat)) = N3.frac (33229062050442474694343836316176689205553573396327054147630124681313346264187400880380327916089715813557662511008469724140832963663330078125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-13438996963184303503095046997646823038640895355020030123789121145217038389242615591274234506210276133085062077216572232452406092115 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (33229062050442474694343836316176689205553573396327054147630124681313346264187400880380327916089715813557662511008469724140832963663330078125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-52801938860180603538692692637909514181024201713970594387525079092284037836814215513967733941831835725691710383155905782833110057450673854798594904102791655 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanH0) - (((-q11EdgeS002G037082P06AtanDown) * q11EdgeS002G037082P06AtanP6) / (13 : Rat))) = N3.frac (-52801938860180603538692692637909514181024201713970594387525079092284037836814215513967733941831835725691710383155905782833110057450673854798594904102791655) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-13438996963184303503095046997646823038640895355020030123789121145217038389242615591274234506210276133085062077216572232452406092115 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (33229062050442474694343836316176689205553573396327054147630124681313346264187400880380327916089715813557662511008469724140832963663330078125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-52801938860174024184406705027920034101433598729507894779992606335562807072127315471407424836457520420764324619424821365655930380445293969871789564747322905 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanH0) + (((-q11EdgeS002G037082P06AtanDown) * q11EdgeS002G037082P06AtanP6) / (13 : Rat))) = N3.frac (-52801938860174024184406705027920034101433598729507894779992606335562807072127315471407424836457520420764324619424821365655930380445293969871789564747322905) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-108007636729 : Int) * 549755813888 - (-54003818365 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G037082P06AtanUp - q11EdgeS002G037082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-52801938860174024184406705027920034101433598729507894779992606335562807072127315471407424836457520420764324619424821365655930380445293969871789564747322905 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-52801938859683583463672246775748633267114286591385525906749220364962741763651015004139231678120748697785477675225273360241715253044605304747370128322860569 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanH0) + (((-q11EdgeS002G037082P06AtanDown) * q11EdgeS002G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P06AtanUp - q11EdgeS002G037082P06AtanDown)) = N3.frac (-52801938859683583463672246775748633267114286591385525906749220364962741763651015004139231678120748697785477675225273360241715253044605304747370128322860569) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G037082P06AtanSeries.lo = N3.frac (-52801938860180603538692692637909514181024201713970594387525079092284037836814215513967733941831835725691710383155905782833110057450673854798594904102791655) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_709875caa7beb824
  have hBridge53 : q11EdgeS002G037082P06AtanSeries.hi = N3.frac (-52801938859683583463672246775748633267114286591385525906749220364962741763651015004139231678120748697785477675225273360241715253044605304747370128322860569) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88e91bf093b7f0a0
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-52801938860180603538692692637909514181024201713970594387525079092284037836814215513967733941831835725691710383155905782833110057450673854798594904102791655 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-52801938860180603538692692637909514181024201713970594387525079092284037836814215513967733941831835725691710383155905782833110057450673854798594904102791655 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanH0) - (((-q11EdgeS002G037082P06AtanDown) * q11EdgeS002G037082P06AtanP6) / (13 : Rat))) = q11EdgeS002G037082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-52801938859683583463672246775748633267114286591385525906749220364962741763651015004139231678120748697785477675225273360241715253044605304747370128322860569 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-52801938859683583463672246775748633267114286591385525906749220364962741763651015004139231678120748697785477675225273360241715253044605304747370128322860569 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G037082P06AtanDown * q11EdgeS002G037082P06AtanH0) + (((-q11EdgeS002G037082P06AtanDown) * q11EdgeS002G037082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P06AtanUp - q11EdgeS002G037082P06AtanDown)) = q11EdgeS002G037082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_136acf7d19358f36 : q11EdgeS002G037082P06AtanShifted.lo = N3.frac (37813972354639310078937587806812113353009377002210223635113306951108566916249126056796959108203850018671116671774099831877399558950276687296037831927692191904942474634221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8aab7c9c78da7a22 : q11EdgeS002G037082P06AtanShifted.hi = N3.frac (37813972354876307719594505575541150908754931334170067856540738160441603680147899003849853537353538721661044665448107589567930212903325403729931800380440031937551582911507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanShifted_exact : atanS q11EdgeS002G037082P06AtanReduced = q11EdgeS002G037082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082P06AtanReduced q11EdgeS002G037082P06AtanRatio q11EdgeS002G037082P06AtanIndex q11EdgeS002G037082P06AtanSeries q11EdgeS002G037082P06AtanShifted
    q11EdgeS002G037082P06AtanIndex_exact q11EdgeS002G037082P06AtanRatio_exact q11EdgeS002G037082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G037082P06AtanSeries.lo = N3.frac (-52801938860180603538692692637909514181024201713970594387525079092284037836814215513967733941831835725691710383155905782833110057450673854798594904102791655) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_709875caa7beb824
  have hBridge9 : q11EdgeS002G037082P06AtanSeries.hi = N3.frac (-52801938859683583463672246775748633267114286591385525906749220364962741763651015004139231678120748697785477675225273360241715253044605304747370128322860569) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88e91bf093b7f0a0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-52801938860180603538692692637909514181024201713970594387525079092284037836814215513967733941831835725691710383155905782833110057450673854798594904102791655 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (37813972354639310078937587806812113353009377002210223635113306951108566916249126056796959108203850018671116671774099831877399558950276687296037831927692191904942474634221 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G037082P06AtanSeries.lo) = N3.frac (37813972354639310078937587806812113353009377002210223635113306951108566916249126056796959108203850018671116671774099831877399558950276687296037831927692191904942474634221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-52801938859683583463672246775748633267114286591385525906749220364962741763651015004139231678120748697785477675225273360241715253044605304747370128322860569 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (37813972354876307719594505575541150908754931334170067856540738160441603680147899003849853537353538721661044665448107589567930212903325403729931800380440031937551582911507 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G037082P06AtanSeries.hi) = N3.frac (37813972354876307719594505575541150908754931334170067856540738160441603680147899003849853537353538721661044665448107589567930212903325403729931800380440031937551582911507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G037082P06AtanShifted.lo = N3.frac (37813972354639310078937587806812113353009377002210223635113306951108566916249126056796959108203850018671116671774099831877399558950276687296037831927692191904942474634221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_136acf7d19358f36
  have hBridge21 : q11EdgeS002G037082P06AtanShifted.hi = N3.frac (37813972354876307719594505575541150908754931334170067856540738160441603680147899003849853537353538721661044665448107589567930212903325403729931800380440031937551582911507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8aab7c9c78da7a22
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (37813972354639310078937587806812113353009377002210223635113306951108566916249126056796959108203850018671116671774099831877399558950276687296037831927692191904942474634221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (37813972354639310078937587806812113353009377002210223635113306951108566916249126056796959108203850018671116671774099831877399558950276687296037831927692191904942474634221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G037082P06AtanSeries.lo) = q11EdgeS002G037082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (37813972354876307719594505575541150908754931334170067856540738160441603680147899003849853537353538721661044665448107589567930212903325403729931800380440031937551582911507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (37813972354876307719594505575541150908754931334170067856540738160441603680147899003849853537353538721661044665448107589567930212903325403729931800380440031937551582911507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G037082P06AtanSeries.hi) = q11EdgeS002G037082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G037082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4657b7eb740d1b67 : q11EdgeS002G037082P06AtanPositive.lo = N3.frac (366088318703656353587132765418205334459015590672176307664660823060830319349021702918035713351944162022735523868275614062396167433925150032359349937527884189314626844337133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c84d54cbe2e522b2 : q11EdgeS002G037082P06AtanPositive.hi = N3.frac (366088318703893351229075344109896510255333342007254169497447756929238497831690311067340720878009382998715798727435290353489161211191238852366505200284390116767778498698259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P06AtanPositive_exact : atanP q11EdgeS002G037082P06AtanMagnitude = q11EdgeS002G037082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082P06AtanMagnitude q11EdgeS002G037082P06AtanReduced q11EdgeS002G037082P06AtanShifted q11EdgeS002G037082P06AtanPositive
    q11EdgeS002G037082P06AtanReduced_exact q11EdgeS002G037082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P06AtanMagnitude = N3.frac (6985037096791063339449) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (6985037096791063339449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5950344667841063339448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082P06AtanShifted.lo = N3.frac (37813972354639310078937587806812113353009377002210223635113306951108566916249126056796959108203850018671116671774099831877399558950276687296037831927692191904942474634221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_136acf7d19358f36
  have hBridge24 : q11EdgeS002G037082P06AtanShifted.hi = N3.frac (37813972354876307719594505575541150908754931334170067856540738160441603680147899003849853537353538721661044665448107589567930212903325403729931800380440031937551582911507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8aab7c9c78da7a22
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (37813972354876307719594505575541150908754931334170067856540738160441603680147899003849853537353538721661044665448107589567930212903325403729931800380440031937551582911507 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (366088318703656353587132765418205334459015590672176307664660823060830319349021702918035713351944162022735523868275614062396167433925150032359349937527884189314626844337133 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P06AtanShifted.hi) = N3.frac (366088318703656353587132765418205334459015590672176307664660823060830319349021702918035713351944162022735523868275614062396167433925150032359349937527884189314626844337133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (37813972354639310078937587806812113353009377002210223635113306951108566916249126056796959108203850018671116671774099831877399558950276687296037831927692191904942474634221 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (366088318703893351229075344109896510255333342007254169497447756929238497831690311067340720878009382998715798727435290353489161211191238852366505200284390116767778498698259 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P06AtanShifted.lo) = N3.frac (366088318703893351229075344109896510255333342007254169497447756929238497831690311067340720878009382998715798727435290353489161211191238852366505200284390116767778498698259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082P06AtanPositive.lo = N3.frac (366088318703656353587132765418205334459015590672176307664660823060830319349021702918035713351944162022735523868275614062396167433925150032359349937527884189314626844337133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4657b7eb740d1b67
  have hBridge46 : q11EdgeS002G037082P06AtanPositive.hi = N3.frac (366088318703893351229075344109896510255333342007254169497447756929238497831690311067340720878009382998715798727435290353489161211191238852366505200284390116767778498698259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c84d54cbe2e522b2
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (366088318703656353587132765418205334459015590672176307664660823060830319349021702918035713351944162022735523868275614062396167433925150032359349937527884189314626844337133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (366088318703656353587132765418205334459015590672176307664660823060830319349021702918035713351944162022735523868275614062396167433925150032359349937527884189314626844337133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P06AtanShifted.hi) = q11EdgeS002G037082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (366088318703893351229075344109896510255333342007254169497447756929238497831690311067340720878009382998715798727435290353489161211191238852366505200284390116767778498698259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (366088318703893351229075344109896510255333342007254169497447756929238497831690311067340720878009382998715798727435290353489161211191238852366505200284390116767778498698259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P06AtanShifted.lo) = q11EdgeS002G037082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082P06AtanValue_exact : atanI q11EdgeS002G037082P06AtanArgument = q11EdgeS002G037082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082P06AtanArgument q11EdgeS002G037082P06AtanMagnitude q11EdgeS002G037082P06AtanPositive q11EdgeS002G037082P06AtanValue
    q11EdgeS002G037082P06AtanMagnitude_exact q11EdgeS002G037082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P06AtanArgument = N3.frac (6985037096791063339449) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (6985037096791063339449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6985037096791063339449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P06AtanPositive.lo = N3.frac (366088318703656353587132765418205334459015590672176307664660823060830319349021702918035713351944162022735523868275614062396167433925150032359349937527884189314626844337133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4657b7eb740d1b67
  have hBridge10 : q11EdgeS002G037082P06AtanPositive.hi = N3.frac (366088318703893351229075344109896510255333342007254169497447756929238497831690311067340720878009382998715798727435290353489161211191238852366505200284390116767778498698259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c84d54cbe2e522b2
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1565414161769 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (366088318703656353587132765418205334459015590672176307664660823060830319349021702918035713351944162022735523868275614062396167433925150032359349937527884189314626844337133 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 49359817667715841050224982175642944758783138239905319397422170173838744630712803536581900118939028544549439507611945432986459827801289777398415039947507423147272551006208 rfl
  have hInt13 : (366088318703656353587132765418205334459015590672176307664660823060830319349021702918035713351944162022735523868275614062396167433925150032359349937527884189314626844337133 : Int) * 1099511627776 < ((1565414161769 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207772366924711807064214418447960577513117393575123024356544870276583874752393651061487472978194678135943185154996075281665799032950327706710094176820492576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS002G037082P06AtanPositive.lo) = N3.frac (1565414161769) 1099511627776 := root129_rdn_cert (1565414161769 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1565414161771 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (366088318703893351229075344109896510255333342007254169497447756929238497831690311067340720878009382998715798727435290353489161211191238852366505200284390116767778498698259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 52809296146646500960122727656743219842339677894061359880996035193515275866254017030414390663016729526601637165895922949210302538112031213860726851386848891136250147241983 rfl
  have hInt17 : (366088318703893351229075344109896510255333342007254169497447756929238497831690311067340720878009382998715798727435290353489161211191238852366505200284390116767778498698259 : Int) * 1099511627776 ≤ (1565414161771 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 204322888445781147154316672966860302429560853920966983872971005256907343516852437567654982434116977153890987496712097765441956322639586270247782365381151108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS002G037082P06AtanPositive.hi) = N3.frac (1565414161771) 1099511627776 := root129_rup_cert (1565414161771 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082P06AtanValue.lo = N3.frac (1565414161769) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G037082P06AtanValue.hi = N3.frac (1565414161771) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1565414161769 : Int) * 1099511627776 = (1565414161769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082P06AtanPositive.lo) = q11EdgeS002G037082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1565414161771 : Int) * 1099511627776 = (1565414161771 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082P06AtanPositive.hi) = q11EdgeS002G037082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082P06 : EV := ⟨⟨((-688736457817 : Rat) / 1099511627776), ((-344368228907 : Rat) / 549755813888)⟩, ⟨((741185408309 : Rat) / 2199023255552), ((741185408311 : Rat) / 2199023255552)⟩, ⟨((1565414161769 : Rat) / 1099511627776), ((1565414161771 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G037082P06AtU_exact : edge q11EdgeS002G037082P06U q11EdgeS002G037082Y = q11EdgeS002G037082P06 := by
  refine q11Edge082_exact q11EdgeS002G037082P06U q11EdgeS002G037082Y q11EdgeS002G037082P06LogArgument q11EdgeS002G037082P06AtanArgument q11EdgeS002G037082P06LogValue q11EdgeS002G037082P06AtanValue q11EdgeS002G037082P06
    q11EdgeS002G037082P06LogArgument_exact q11EdgeS002G037082P06AtanArgument_exact q11EdgeS002G037082P06LogValue_exact q11EdgeS002G037082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P06U = N3.frac (6985037096791063339449) (5040830206232774005000) := rfl
  have hBridge5 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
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
  have hInt17 : 0 < (5040830206232774005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040830206232774004999 rfl
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (6985037096791063339449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6985037096791063339449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082P06LogValue.lo = N3.frac (741185408309) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G037082P06LogValue.hi = N3.frac (741185408311) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (741185408309 : Int) * (2199023255552 : Int) = (741185408309 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.lo) = N3.frac (741185408309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (741185408311 : Int) * (2199023255552 : Int) = (741185408311 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.hi) = N3.frac (741185408311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082P06AtanValue.lo = N3.frac (1565414161769) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G037082P06AtanValue.hi = N3.frac (1565414161771) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((741185408309 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1457837847243 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1457837847243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6985037096791063339449 : Int) * (-1457837847243 : Int) * (11084902850794854253994977525760000 : Int) = (-10183051444098378402143188717789107 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10183051444098378402143188717789107) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (1565414161769 : Int) * (8660080352183479885933576192 : Int) = (2530815908364835685644609375 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082P06AtanValue.lo) = N3.frac (2530815908364835685644609375) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10183051444098378402143188717789107 : Int) * 8660080352183479885933576192 + (2530815908364835685644609375 : Int) * 11084902850794854253994977525760000) * (11084902850794854253994977525760000 : Int) = (-6943607081391388724518088717789107 : Int) * 11084902850794854253994977525760000 * 8660080352183479885933576192 := rfl
  have hBridge57 : ((q11EdgeS002G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P06AtanValue.lo)) = N3.frac (-6943607081391388724518088717789107) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((741185408311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1457837847241 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1457837847241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6985037096791063339449 : Int) * (-1457837847241 : Int) * (11084902850794854253994977525760000 : Int) = (-10183051444084408327949606591110209 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10183051444084408327949606591110209) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (1565414161771 : Int) * (8660080352183479885933576192 : Int) = (2530815908368069099485078125 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082P06AtanValue.hi) = N3.frac (2530815908368069099485078125) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10183051444084408327949606591110209 : Int) * 8660080352183479885933576192 + (2530815908368069099485078125 : Int) * 11084902850794854253994977525760000) * (11084902850794854253994977525760000 : Int) = (-6943607081373279880608706591110209 : Int) * 11084902850794854253994977525760000 * 8660080352183479885933576192 := rfl
  have hBridge77 : ((q11EdgeS002G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P06AtanValue.hi)) = N3.frac (-6943607081373279880608706591110209) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11084902850794854253994977525760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-688736457817 : Int) * 11084902850794854253994977525760000 ≤ (-6943607081391388724518088717789107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4406846383218675147783545414483968 rfl
  have hInt80 : (-6943607081391388724518088717789107 : Int) * 1099511627776 < ((-688736457817 : Int)+1) * 11084902850794854253994977525760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6678056467576179106211432111276031 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P06AtanValue.lo))) = N3.frac (-688736457817) 1099511627776 := root129_rdn_cert (-688736457817 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11084902850794854253994977525760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-688736457814 : Int)-1) * 11084902850794854253994977525760000 < (-6943607081373279880608706591110209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147925125575212182909367212834815 rfl
  have hInt84 : (-6943607081373279880608706591110209 : Int) * 1099511627776 ≤ (-688736457814 : Int) * 11084902850794854253994977525760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8936977725219642071085610312925184 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P06AtanValue.hi))) = N3.frac (-688736457814) 1099511627776 := root129_rup_cert (-688736457814 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082P06.g.lo = N3.frac (-688736457817) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-688736457817 : Int) * 1099511627776 = (-688736457817 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P06AtanValue.lo))) = q11EdgeS002G037082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082P06.g.hi = N3.frac (-344368228907) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-688736457814 : Int) * 549755813888 = (-344368228907 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P06AtanValue.hi))) = q11EdgeS002G037082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082P06.l.lo = N3.frac (741185408309) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (741185408309 : Int) * 2199023255552 = (741185408309 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.lo) = q11EdgeS002G037082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082P06.l.hi = N3.frac (741185408311) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (741185408311 : Int) * 2199023255552 = (741185408311 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P06LogValue.hi) = q11EdgeS002G037082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082P06.a.lo = N3.frac (1565414161769) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1565414161769 : Int) * 1099511627776 = (1565414161769 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G037082P06AtanValue.lo = q11EdgeS002G037082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082P06.a.hi = N3.frac (1565414161771) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1565414161771 : Int) * 1099511627776 = (1565414161771 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G037082P06AtanValue.hi = q11EdgeS002G037082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082P06_exact : edge (q11EdgeS002G037082X - pinnedEdge 6) q11EdgeS002G037082Y = q11EdgeS002G037082P06 := by
  rw [q11EdgeS002G037082P06U_exact]
  exact q11EdgeS002G037082P06AtU_exact

end Li2Lean.P0.Q11Data
end
