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
def q11EdgeS002G037082F00U : Rat := ((14546282406140224346949 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082F00LogArgument : Rat := ((212664920261711085535956319826065273525608601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082F00AtanArgument : Rat := ((14546282406140224346949 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082F00U_exact : q11EdgeS002G037082X + frequencyEdge 0 = q11EdgeS002G037082F00U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 2 + (1 : Int) * 5040830206232774005000) * (5040830206232774005000 : Int) = (14546282406140224346949 : Int) * 5040830206232774005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G037082X + frequencyEdge 0) = N3.frac (14546282406140224346949) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082F00U = N3.frac (14546282406140224346949) (5040830206232774005000) := rfl
  have hInt9 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14546282406140224346949 : Int) * 5040830206232774005000 = (14546282406140224346949 : Int) * 5040830206232774005000 := rfl
  have hBridge12 : (q11EdgeS002G037082X + frequencyEdge 0) = q11EdgeS002G037082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082F00LogArgument_exact : q11EdgeS002G037082F00U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082F00LogArgument := by
  have hBridge1 : q11EdgeS002G037082F00U = N3.frac (14546282406140224346949) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14546282406140224346949 : Int) * (14546282406140224346949 : Int) * (25409969168068750907205373797403740025000000 : Int) = (211594331839184634737853819826065273525608601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082F00U * q11EdgeS002G037082F00U) = N3.frac (211594331839184634737853819826065273525608601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00U ^ 2) = (q11EdgeS002G037082F00U * q11EdgeS002G037082F00U) := pow_two q11EdgeS002G037082F00U
  have hBridge8 : (q11EdgeS002G037082F00U ^ 2) = N3.frac (211594331839184634737853819826065273525608601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211594331839184634737853819826065273525608601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (212664920261711085535956319826065273525608601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082F00U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (212664920261711085535956319826065273525608601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082F00LogArgument = N3.frac (212664920261711085535956319826065273525608601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212664920261711085535956319826065273525608601 : Int) * 25409969168068750907205373797403740025000000 = (212664920261711085535956319826065273525608601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082F00U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082F00AtanArgument_exact : q11EdgeS002G037082F00U / q11EdgeS002G037082Y = q11EdgeS002G037082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G037082F00U = N3.frac (14546282406140224346949) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14546282406140224346949 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (14546282406140224346949 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082F00U / q11EdgeS002G037082Y) = N3.frac (14546282406140224346949) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082F00AtanArgument = N3.frac (14546282406140224346949) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14546282406140224346949 : Int) * 1034692428950000000000 = (14546282406140224346949 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082F00U / q11EdgeS002G037082Y) = q11EdgeS002G037082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082F00LogK : Int := 3
def q11EdgeS002G037082F00LogDown : Rat := ((1150274677141 : Rat) / 1099511627776)
def q11EdgeS002G037082F00LogUp : Rat := ((575137338571 : Rat) / 549755813888)
def q11EdgeS002G037082F00LogY : Rat := ((50763049365 : Rat) / 2249786304917)
theorem q11EdgeS002G037082F00LogK_exact : logRed q11EdgeS002G037082F00LogArgument = q11EdgeS002G037082F00LogK := by
  have hBridge1 : q11EdgeS002G037082F00LogArgument = N3.frac (212664920261711085535956319826065273525608601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4114950834836266717166185050759335112351401 : Int) * 212664920261711085535956319826065273525608601 + (-34439462928235709699343480600251044066638028 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082F00LogArgument.num = (212664920261711085535956319826065273525608601 : Int) ∧ q11EdgeS002G037082F00LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (4114950834836266717166185050759335112351401) (-34439462928235709699343480600251044066638028) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212664920261711085535956319826065273525608601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212664920261711085535956319826065273525608601 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212664920261711085535956319826065273525608601 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25409969168068750907205373797403740025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25409969168068750907205373797403740025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25409969168068750907205373797403740025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (203279753344550007257642990379229920200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212664920261711085535956319826065273525608601 : Int) * 1 * (203279753344550007257642990379229920200000000 : Int) = (212664920261711085535956319826065273525608601 : Int) * 25409969168068750907205373797403740025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082F00LogArgument / pow2z (3 : Int)) = N3.frac (212664920261711085535956319826065273525608601) (203279753344550007257642990379229920200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (203279753344550007257642990379229920200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203279753344550007257642990379229920199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212664920261711085535956319826065273525608601 : Int) * 3 ≤ (4 : Int) * 203279753344550007257642990379229920200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175124252593066772422703002038723860223174197 rfl
  have hBridge42 : (q11EdgeS002G037082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (203279753344550007257642990379229920200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203279753344550007257642990379229920199999999 rfl
  have hInt45 : (2 : Int) * 203279753344550007257642990379229920200000000 ≤ (212664920261711085535956319826065273525608601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231435254096033242092582978719735980176825803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G037082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G037082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212664920261711085535956319826065273525608601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G037082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G037082F00LogDown_exact : rdn (q11EdgeS002G037082F00LogArgument / pow2z q11EdgeS002G037082F00LogK) = q11EdgeS002G037082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G037082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G037082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F00LogArgument = N3.frac (212664920261711085535956319826065273525608601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203279753344550007257642990379229920200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212664920261711085535956319826065273525608601 : Int) * 1 * (203279753344550007257642990379229920200000000 : Int) = (212664920261711085535956319826065273525608601 : Int) * 25409969168068750907205373797403740025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F00LogArgument / pow2z q11EdgeS002G037082F00LogK) = N3.frac (212664920261711085535956319826065273525608601) (203279753344550007257642990379229920200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203279753344550007257642990379229920200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1150274677141 : Int) * 203279753344550007257642990379229920200000000 ≤ (212664920261711085535956319826065273525608601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102825054448805025681024477106397158376101376 rfl
  have hInt18 : (212664920261711085535956319826065273525608601 : Int) * 1099511627776 < ((1150274677141 : Int)+1) * 203279753344550007257642990379229920200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100454698895744981576618513272832761823898623 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082F00LogArgument / pow2z q11EdgeS002G037082F00LogK)) = N3.frac (1150274677141) 1099511627776 := root129_rdn_cert (1150274677141 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082F00LogDown = N3.frac (1150274677141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150274677141 : Int) * 1099511627776 = (1150274677141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082F00LogArgument / pow2z q11EdgeS002G037082F00LogK)) = q11EdgeS002G037082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082F00LogUp_exact : rup (q11EdgeS002G037082F00LogArgument / pow2z q11EdgeS002G037082F00LogK) = q11EdgeS002G037082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G037082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G037082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F00LogArgument = N3.frac (212664920261711085535956319826065273525608601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203279753344550007257642990379229920200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212664920261711085535956319826065273525608601 : Int) * 1 * (203279753344550007257642990379229920200000000 : Int) = (212664920261711085535956319826065273525608601 : Int) * 25409969168068750907205373797403740025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F00LogArgument / pow2z q11EdgeS002G037082F00LogK) = N3.frac (212664920261711085535956319826065273525608601) (203279753344550007257642990379229920200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203279753344550007257642990379229920200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1150274677142 : Int)-1) * 203279753344550007257642990379229920200000000 < (212664920261711085535956319826065273525608601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102825054448805025681024477106397158376101375 rfl
  have hInt18 : (212664920261711085535956319826065273525608601 : Int) * 1099511627776 ≤ (1150274677142 : Int) * 203279753344550007257642990379229920200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100454698895744981576618513272832761823898624 rfl
  have hBridge19 : (rup (q11EdgeS002G037082F00LogArgument / pow2z q11EdgeS002G037082F00LogK)) = N3.frac (1150274677142) 1099511627776 := root129_rup_cert (1150274677142 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082F00LogUp = N3.frac (575137338571) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150274677142 : Int) * 549755813888 = (575137338571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082F00LogArgument / pow2z q11EdgeS002G037082F00LogK)) = q11EdgeS002G037082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082F00LogY_exact : logCoordinate q11EdgeS002G037082F00LogDown = q11EdgeS002G037082F00LogY := by
  have hBridge1 : q11EdgeS002G037082F00LogDown = N3.frac (1150274677141) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1150274677141 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (50763049365 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082F00LogDown - (1 : Rat)) = N3.frac (50763049365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1150274677141 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2249786304917 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082F00LogDown + (1 : Rat)) = N3.frac (2249786304917) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50763049365 : Int) * 1099511627776 * (2249786304917 : Int) = (50763049365 : Int) * 1099511627776 * (2249786304917 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082F00LogDown - (1 : Rat)) / (q11EdgeS002G037082F00LogDown + (1 : Rat))) = N3.frac (50763049365) (2249786304917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082F00LogDown = ((q11EdgeS002G037082F00LogDown - (1 : Rat)) / (q11EdgeS002G037082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082F00LogDown = N3.frac (50763049365) (2249786304917) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt23 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50763049365 : Int) * 2249786304917 = (50763049365 : Int) * 2249786304917 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082F00LogDown = q11EdgeS002G037082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082F00LogH0 : Rat := ((36549302268012941801081704377494952729066552189374504927284964109219800760131835848318124009512512268964329638762563172065764 : Rat) / 36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939)
def q11EdgeS002G037082F00LogH1 : Rat := ((7221967437435365599737184737977825193230541409438690316506627755792926116101083575453179359223780491 : Rat) / 21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353)
def q11EdgeS002G037082F00LogH2 : Rat := ((1426915525441485593853306707766200845025331599906821810966918642989846049184 : Rat) / 7131983046756501420261308236551636247527257807371413504850930289845287585295)
def q11EdgeS002G037082F00LogH3 : Rat := ((281922519411374427793409604772148383641239193268231 : Rat) / 1972676178918463373587873858613579328375036677510717)
def q11EdgeS002G037082F00LogH4 : Rat := ((55700114580340474324274804 : Rat) / 501092303361416761339312011)
def q11EdgeS002G037082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082F00LogP1 : Rat := ((2576887180833426903225 : Rat) / 5061538417792088498376889)
def q11EdgeS002G037082F00LogP2 : Rat := ((6640347542743646605469806714019213515400625 : Rat) / 25619171154785238618024335826150380887987489318321)
def q11EdgeS002G037082F00LogP3 : Rat := ((17111426459174849252972238508874521937422949439777908738979515625 : Rat) / 129672419031936389459296513391847931773222869224934790997289641633550683369)
def q11EdgeS002G037082F00LogP4 : Rat := ((44094215488421585582049159811131929176521345147560611065326131208766550054054250390625 : Rat) / 656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041)
def q11EdgeS002G037082F00LogP5 : Rat := ((113625818641020327786306350961968629994750620922612355991647870774031852155113036639628944946707340322265625 : Rat) / 3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449)
def q11EdgeS002G037082F00LogP6 : Rat := ((292800915467749118948321665087693351839019857398640410266152293503139715634032505856677008666487840388351668922349513359619140625 : Rat) / 16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161)
theorem q11EdgeS002G037082F00LogH6_exact : hsum (q11EdgeS002G037082F00LogY ^ 2) 6 0 = q11EdgeS002G037082F00LogH6 := by
  have hBridge1 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt2 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge6 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge8 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082F00LogH5_exact : hsum (q11EdgeS002G037082F00LogY ^ 2) 5 1 = q11EdgeS002G037082F00LogH5 := by
  have hBridge1 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt2 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge6 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge8 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2576887180833426903225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5061538417792088498376889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH6)) = q11EdgeS002G037082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 5 0 q11EdgeS002G037082F00LogH6 q11EdgeS002G037082F00LogH5 q11EdgeS002G037082F00LogH6_exact hBridge32
theorem q11EdgeS002G037082F00LogH4_exact : hsum (q11EdgeS002G037082F00LogY ^ 2) 4 2 = q11EdgeS002G037082F00LogH4 := by
  have hBridge1 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt2 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge6 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge8 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F00LogH4 = N3.frac (55700114580340474324274804) (501092303361416761339312011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55676922595712973482145779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2576887180833426903225 : Int) * (1 : Int) * (55676922595712973482145779 : Int) = (2576887180833426903225 : Int) * 5061538417792088498376889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH5) = N3.frac (2576887180833426903225) (55676922595712973482145779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55676922595712973482145779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501092303361416761339312011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55676922595712973482145779 + (2576887180833426903225 : Int) * 9) * (501092303361416761339312011 : Int) = (55700114580340474324274804 : Int) * 9 * 55676922595712973482145779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH5)) = N3.frac (55700114580340474324274804) (501092303361416761339312011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501092303361416761339312011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501092303361416761339312011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55700114580340474324274804 : Int) * 501092303361416761339312011 = (55700114580340474324274804 : Int) * 501092303361416761339312011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH5)) = q11EdgeS002G037082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 4 1 q11EdgeS002G037082F00LogH5 q11EdgeS002G037082F00LogH4 q11EdgeS002G037082F00LogH5_exact hBridge32
theorem q11EdgeS002G037082F00LogH3_exact : hsum (q11EdgeS002G037082F00LogY ^ 2) 3 3 = q11EdgeS002G037082F00LogH3 := by
  have hBridge1 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt2 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge6 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge8 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F00LogH3 = N3.frac (281922519411374427793409604772148383641239193268231) (1972676178918463373587873858613579328375036677510717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F00LogH4 = N3.frac (55700114580340474324274804) (501092303361416761339312011) := rfl
  have hInt19 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501092303361416761339312011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (281810882702637624798267694087654189767862382501531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2576887180833426903225 : Int) * (55700114580340474324274804 : Int) * (281810882702637624798267694087654189767862382501531 : Int) = (15948101248114713591701526356313410482401538100 : Int) * 5061538417792088498376889 * 501092303361416761339312011 := rfl
  have hBridge23 : ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH4) = N3.frac (15948101248114713591701526356313410482401538100) (281810882702637624798267694087654189767862382501531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (281810882702637624798267694087654189767862382501531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1972676178918463373587873858613579328375036677510717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 281810882702637624798267694087654189767862382501531 + (15948101248114713591701526356313410482401538100 : Int) * 7) * (1972676178918463373587873858613579328375036677510717 : Int) = (281922519411374427793409604772148383641239193268231 : Int) * 7 * 281810882702637624798267694087654189767862382501531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH4)) = N3.frac (281922519411374427793409604772148383641239193268231) (1972676178918463373587873858613579328375036677510717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1972676178918463373587873858613579328375036677510717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1972676178918463373587873858613579328375036677510717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281922519411374427793409604772148383641239193268231 : Int) * 1972676178918463373587873858613579328375036677510717 = (281922519411374427793409604772148383641239193268231 : Int) * 1972676178918463373587873858613579328375036677510717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH4)) = q11EdgeS002G037082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 3 2 q11EdgeS002G037082F00LogH4 q11EdgeS002G037082F00LogH3 q11EdgeS002G037082F00LogH4_exact hBridge32
theorem q11EdgeS002G037082F00LogH2_exact : hsum (q11EdgeS002G037082F00LogY ^ 2) 2 4 = q11EdgeS002G037082F00LogH2 := by
  have hBridge1 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt2 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge6 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge8 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F00LogH2 = N3.frac (1426915525441485593853306707766200845025331599906821810966918642989846049184) (7131983046756501420261308236551636247527257807371413504850930289845287585295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F00LogH3 = N3.frac (281922519411374427793409604772148383641239193268231) (1972676178918463373587873858613579328375036677510717) := rfl
  have hInt19 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1972676178918463373587873858613579328375036677510717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1426396609351300284052261647310327249505451561474282700970186057969057517059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2576887180833426903225 : Int) * (281922519411374427793409604772148383641239193268231 : Int) * (1426396609351300284052261647310327249505451561474282700970186057969057517059 : Int) = (103783218037061960209012091174719103976007686507821999346517004157706425 : Int) * 5061538417792088498376889 * 1972676178918463373587873858613579328375036677510717 := rfl
  have hBridge23 : ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH3) = N3.frac (103783218037061960209012091174719103976007686507821999346517004157706425) (1426396609351300284052261647310327249505451561474282700970186057969057517059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1426396609351300284052261647310327249505451561474282700970186057969057517059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7131983046756501420261308236551636247527257807371413504850930289845287585295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1426396609351300284052261647310327249505451561474282700970186057969057517059 + (103783218037061960209012091174719103976007686507821999346517004157706425 : Int) * 5) * (7131983046756501420261308236551636247527257807371413504850930289845287585295 : Int) = (1426915525441485593853306707766200845025331599906821810966918642989846049184 : Int) * 5 * 1426396609351300284052261647310327249505451561474282700970186057969057517059 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH3)) = N3.frac (1426915525441485593853306707766200845025331599906821810966918642989846049184) (7131983046756501420261308236551636247527257807371413504850930289845287585295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7131983046756501420261308236551636247527257807371413504850930289845287585295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7131983046756501420261308236551636247527257807371413504850930289845287585295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1426915525441485593853306707766200845025331599906821810966918642989846049184 : Int) * 7131983046756501420261308236551636247527257807371413504850930289845287585295 = (1426915525441485593853306707766200845025331599906821810966918642989846049184 : Int) * 7131983046756501420261308236551636247527257807371413504850930289845287585295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH3)) = q11EdgeS002G037082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 2 3 q11EdgeS002G037082F00LogH3 q11EdgeS002G037082F00LogH2 q11EdgeS002G037082F00LogH3_exact hBridge32
theorem q11EdgeS002G037082F00LogH1_exact : hsum (q11EdgeS002G037082F00LogY ^ 2) 1 5 = q11EdgeS002G037082F00LogH1 := by
  have hBridge1 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt2 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge6 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge8 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F00LogH1 = N3.frac (7221967437435365599737184737977825193230541409438690316506627755792926116101083575453179359223780491) (21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F00LogH2 = N3.frac (1426915525441485593853306707766200845025331599906821810966918642989846049184) (7131983046756501420261308236551636247527257807371413504850930289845287585295) := rfl
  have hInt19 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7131983046756501420261308236551636247527257807371413504850930289845287585295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7219761237239980185024492151640657588691003020277105345357899287839512370199965507967772805928849451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2576887180833426903225 : Int) * (1426915525441485593853306707766200845025331599906821810966918642989846049184 : Int) * (7219761237239980185024492151640657588691003020277105345357899287839512370199965507967772805928849451 : Int) = (735400065128471570897528779055868179846129720528323716242822651137915300372689161802184431643680 : Int) * 5061538417792088498376889 * 7131983046756501420261308236551636247527257807371413504850930289845287585295 := rfl
  have hBridge23 : ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH2) = N3.frac (735400065128471570897528779055868179846129720528323716242822651137915300372689161802184431643680) (7219761237239980185024492151640657588691003020277105345357899287839512370199965507967772805928849451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7219761237239980185024492151640657588691003020277105345357899287839512370199965507967772805928849451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7219761237239980185024492151640657588691003020277105345357899287839512370199965507967772805928849451 + (735400065128471570897528779055868179846129720528323716242822651137915300372689161802184431643680 : Int) * 3) * (21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353 : Int) = (7221967437435365599737184737977825193230541409438690316506627755792926116101083575453179359223780491 : Int) * 3 * 7219761237239980185024492151640657588691003020277105345357899287839512370199965507967772805928849451 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH2)) = N3.frac (7221967437435365599737184737977825193230541409438690316506627755792926116101083575453179359223780491) (21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7221967437435365599737184737977825193230541409438690316506627755792926116101083575453179359223780491 : Int) * 21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353 = (7221967437435365599737184737977825193230541409438690316506627755792926116101083575453179359223780491 : Int) * 21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH2)) = q11EdgeS002G037082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 1 4 q11EdgeS002G037082F00LogH2 q11EdgeS002G037082F00LogH1 q11EdgeS002G037082F00LogH2_exact hBridge32
theorem q11EdgeS002G037082F00LogH0_exact : hsum (q11EdgeS002G037082F00LogY ^ 2) 0 6 = q11EdgeS002G037082F00LogH0 := by
  have hBridge1 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt2 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge6 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge8 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F00LogH0 = N3.frac (36549302268012941801081704377494952729066552189374504927284964109219800760131835848318124009512512268964329638762563172065764) (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F00LogH1 = N3.frac (7221967437435365599737184737977825193230541409438690316506627755792926116101083575453179359223780491) (21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353) := rfl
  have hInt19 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2576887180833426903225 : Int) * (7221967437435365599737184737977825193230541409438690316506627755792926116101083575453179359223780491 : Int) * (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 : Int) = (6203398436641209216383102802823791204923132280652069810984895301640291971322134605665737825460409532576790198130433327825 : Int) * 5061538417792088498376889 * 21659283711719940555073476454921972766073009060831316036073697863518537110599896523903318417786548353 := rfl
  have hBridge23 : ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH1) = N3.frac (6203398436641209216383102802823791204923132280652069810984895301640291971322134605665737825460409532576790198130433327825) (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 + (6203398436641209216383102802823791204923132280652069810984895301640291971322134605665737825460409532576790198130433327825 : Int) * 1) * (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 : Int) = (36549302268012941801081704377494952729066552189374504927284964109219800760131835848318124009512512268964329638762563172065764 : Int) * 1 * 36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH1)) = N3.frac (36549302268012941801081704377494952729066552189374504927284964109219800760131835848318124009512512268964329638762563172065764) (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36549302268012941801081704377494952729066552189374504927284964109219800760131835848318124009512512268964329638762563172065764 : Int) * 36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 = (36549302268012941801081704377494952729066552189374504927284964109219800760131835848318124009512512268964329638762563172065764 : Int) * 36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082F00LogY ^ 2) * q11EdgeS002G037082F00LogH1)) = q11EdgeS002G037082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 0 5 q11EdgeS002G037082F00LogH1 q11EdgeS002G037082F00LogH0 q11EdgeS002G037082F00LogH1_exact hBridge32
theorem q11EdgeS002G037082F00LogP0_exact : (q11EdgeS002G037082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082F00LogP0 := by
  have hBridge1 : q11EdgeS002G037082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082F00LogP1_exact : (q11EdgeS002G037082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082F00LogP1 := by
  have hBridge1 : q11EdgeS002G037082F00LogP1 = N3.frac (2576887180833426903225) (5061538417792088498376889) := rfl
  have hBridge2 : q11EdgeS002G037082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt4 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge8 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge10 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2576887180833426903225 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 1 * 5061538417792088498376889 := rfl
  have hBridge15 : (q11EdgeS002G037082F00LogP0 * (q11EdgeS002G037082F00LogY ^ 2)) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2576887180833426903225 : Int) * 5061538417792088498376889 = (2576887180833426903225 : Int) * 5061538417792088498376889 := rfl
  have hBridge19 : (q11EdgeS002G037082F00LogP0 * (q11EdgeS002G037082F00LogY ^ 2)) = q11EdgeS002G037082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 0 q11EdgeS002G037082F00LogP0 q11EdgeS002G037082F00LogP1 q11EdgeS002G037082F00LogP0_exact hBridge19
theorem q11EdgeS002G037082F00LogP2_exact : (q11EdgeS002G037082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082F00LogP2 := by
  have hBridge1 : q11EdgeS002G037082F00LogP2 = N3.frac (6640347542743646605469806714019213515400625) (25619171154785238618024335826150380887987489318321) := rfl
  have hBridge2 : q11EdgeS002G037082F00LogP1 = N3.frac (2576887180833426903225) (5061538417792088498376889) := rfl
  have hBridge3 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt4 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge8 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge10 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge9.trans hBridge8
  have hInt11 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25619171154785238618024335826150380887987489318321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2576887180833426903225 : Int) * (2576887180833426903225 : Int) * (25619171154785238618024335826150380887987489318321 : Int) = (6640347542743646605469806714019213515400625 : Int) * 5061538417792088498376889 * 5061538417792088498376889 := rfl
  have hBridge15 : (q11EdgeS002G037082F00LogP1 * (q11EdgeS002G037082F00LogY ^ 2)) = N3.frac (6640347542743646605469806714019213515400625) (25619171154785238618024335826150380887987489318321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25619171154785238618024335826150380887987489318321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25619171154785238618024335826150380887987489318321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6640347542743646605469806714019213515400625 : Int) * 25619171154785238618024335826150380887987489318321 = (6640347542743646605469806714019213515400625 : Int) * 25619171154785238618024335826150380887987489318321 := rfl
  have hBridge19 : (q11EdgeS002G037082F00LogP1 * (q11EdgeS002G037082F00LogY ^ 2)) = q11EdgeS002G037082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 1 q11EdgeS002G037082F00LogP1 q11EdgeS002G037082F00LogP2 q11EdgeS002G037082F00LogP1_exact hBridge19
theorem q11EdgeS002G037082F00LogP3_exact : (q11EdgeS002G037082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082F00LogP3 := by
  have hBridge1 : q11EdgeS002G037082F00LogP3 = N3.frac (17111426459174849252972238508874521937422949439777908738979515625) (129672419031936389459296513391847931773222869224934790997289641633550683369) := rfl
  have hBridge2 : q11EdgeS002G037082F00LogP2 = N3.frac (6640347542743646605469806714019213515400625) (25619171154785238618024335826150380887987489318321) := rfl
  have hBridge3 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt4 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge8 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge10 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge9.trans hBridge8
  have hInt11 : (25619171154785238618024335826150380887987489318321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129672419031936389459296513391847931773222869224934790997289641633550683369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6640347542743646605469806714019213515400625 : Int) * (2576887180833426903225 : Int) * (129672419031936389459296513391847931773222869224934790997289641633550683369 : Int) = (17111426459174849252972238508874521937422949439777908738979515625 : Int) * 25619171154785238618024335826150380887987489318321 * 5061538417792088498376889 := rfl
  have hBridge15 : (q11EdgeS002G037082F00LogP2 * (q11EdgeS002G037082F00LogY ^ 2)) = N3.frac (17111426459174849252972238508874521937422949439777908738979515625) (129672419031936389459296513391847931773222869224934790997289641633550683369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129672419031936389459296513391847931773222869224934790997289641633550683369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129672419031936389459296513391847931773222869224934790997289641633550683369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17111426459174849252972238508874521937422949439777908738979515625 : Int) * 129672419031936389459296513391847931773222869224934790997289641633550683369 = (17111426459174849252972238508874521937422949439777908738979515625 : Int) * 129672419031936389459296513391847931773222869224934790997289641633550683369 := rfl
  have hBridge19 : (q11EdgeS002G037082F00LogP2 * (q11EdgeS002G037082F00LogY ^ 2)) = q11EdgeS002G037082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 2 q11EdgeS002G037082F00LogP2 q11EdgeS002G037082F00LogP3 q11EdgeS002G037082F00LogP2_exact hBridge19
theorem q11EdgeS002G037082F00LogP4_exact : (q11EdgeS002G037082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082F00LogP4 := by
  have hBridge1 : q11EdgeS002G037082F00LogP4 = N3.frac (44094215488421585582049159811131929176521345147560611065326131208766550054054250390625) (656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041) := rfl
  have hBridge2 : q11EdgeS002G037082F00LogP3 = N3.frac (17111426459174849252972238508874521937422949439777908738979515625) (129672419031936389459296513391847931773222869224934790997289641633550683369) := rfl
  have hBridge3 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt4 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge8 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge10 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge9.trans hBridge8
  have hInt11 : (129672419031936389459296513391847931773222869224934790997289641633550683369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17111426459174849252972238508874521937422949439777908738979515625 : Int) * (2576887180833426903225 : Int) * (656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041 : Int) = (44094215488421585582049159811131929176521345147560611065326131208766550054054250390625 : Int) * 129672419031936389459296513391847931773222869224934790997289641633550683369 * 5061538417792088498376889 := rfl
  have hBridge15 : (q11EdgeS002G037082F00LogP3 * (q11EdgeS002G037082F00LogY ^ 2)) = N3.frac (44094215488421585582049159811131929176521345147560611065326131208766550054054250390625) (656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44094215488421585582049159811131929176521345147560611065326131208766550054054250390625 : Int) * 656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041 = (44094215488421585582049159811131929176521345147560611065326131208766550054054250390625 : Int) * 656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041 := rfl
  have hBridge19 : (q11EdgeS002G037082F00LogP3 * (q11EdgeS002G037082F00LogY ^ 2)) = q11EdgeS002G037082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 3 q11EdgeS002G037082F00LogP3 q11EdgeS002G037082F00LogP4 q11EdgeS002G037082F00LogP3_exact hBridge19
theorem q11EdgeS002G037082F00LogP5_exact : (q11EdgeS002G037082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082F00LogP5 := by
  have hBridge1 : q11EdgeS002G037082F00LogP5 = N3.frac (113625818641020327786306350961968629994750620922612355991647870774031852155113036639628944946707340322265625) (3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449) := rfl
  have hBridge2 : q11EdgeS002G037082F00LogP4 = N3.frac (44094215488421585582049159811131929176521345147560611065326131208766550054054250390625) (656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041) := rfl
  have hBridge3 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt4 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge8 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge10 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge9.trans hBridge8
  have hInt11 : (656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44094215488421585582049159811131929176521345147560611065326131208766550054054250390625 : Int) * (2576887180833426903225 : Int) * (3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449 : Int) = (113625818641020327786306350961968629994750620922612355991647870774031852155113036639628944946707340322265625 : Int) * 656341930658180016820408377421877962608273001843373213214354480712682942745451409815252073266259041 * 5061538417792088498376889 := rfl
  have hBridge15 : (q11EdgeS002G037082F00LogP4 * (q11EdgeS002G037082F00LogY ^ 2)) = N3.frac (113625818641020327786306350961968629994750620922612355991647870774031852155113036639628944946707340322265625) (3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113625818641020327786306350961968629994750620922612355991647870774031852155113036639628944946707340322265625 : Int) * 3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449 = (113625818641020327786306350961968629994750620922612355991647870774031852155113036639628944946707340322265625 : Int) * 3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449 := rfl
  have hBridge19 : (q11EdgeS002G037082F00LogP4 * (q11EdgeS002G037082F00LogY ^ 2)) = q11EdgeS002G037082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 4 q11EdgeS002G037082F00LogP4 q11EdgeS002G037082F00LogP5 q11EdgeS002G037082F00LogP4_exact hBridge19
theorem q11EdgeS002G037082F00LogP6_exact : (q11EdgeS002G037082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082F00LogP6 := by
  have hBridge1 : q11EdgeS002G037082F00LogP6 = N3.frac (292800915467749118948321665087693351839019857398640410266152293503139715634032505856677008666487840388351668922349513359619140625) (16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161) := rfl
  have hBridge2 : q11EdgeS002G037082F00LogP5 = N3.frac (113625818641020327786306350961968629994750620922612355991647870774031852155113036639628944946707340322265625) (3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449) := rfl
  have hBridge3 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hInt4 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge8 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge10 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge9.trans hBridge8
  have hInt11 : (3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113625818641020327786306350961968629994750620922612355991647870774031852155113036639628944946707340322265625 : Int) * (2576887180833426903225 : Int) * (16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161 : Int) = (292800915467749118948321665087693351839019857398640410266152293503139715634032505856677008666487840388351668922349513359619140625 : Int) * 3322099897234209144715029206790193539805602641553986623406725383083469133469137610337496206517004714493795713505857521703449 * 5061538417792088498376889 := rfl
  have hBridge15 : (q11EdgeS002G037082F00LogP5 * (q11EdgeS002G037082F00LogY ^ 2)) = N3.frac (292800915467749118948321665087693351839019857398640410266152293503139715634032505856677008666487840388351668922349513359619140625) (16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292800915467749118948321665087693351839019857398640410266152293503139715634032505856677008666487840388351668922349513359619140625 : Int) * 16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161 = (292800915467749118948321665087693351839019857398640410266152293503139715634032505856677008666487840388351668922349513359619140625 : Int) * 16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161 := rfl
  have hBridge19 : (q11EdgeS002G037082F00LogP5 * (q11EdgeS002G037082F00LogY ^ 2)) = q11EdgeS002G037082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00LogY ^ 2) 5 q11EdgeS002G037082F00LogP5 q11EdgeS002G037082F00LogP6 q11EdgeS002G037082F00LogP5_exact hBridge19
def q11EdgeS002G037082F00LogPositive : QI := ⟨((2335996234625 : Rat) / 1099511627776), ((2335996234627 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082F00LogPositive_exact : logPos q11EdgeS002G037082F00LogArgument q11EdgeS002G037082F00LogK = q11EdgeS002G037082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082F00LogArgument q11EdgeS002G037082F00LogK q11EdgeS002G037082F00LogDown q11EdgeS002G037082F00LogUp q11EdgeS002G037082F00LogY q11EdgeS002G037082F00LogH0 q11EdgeS002G037082F00LogP6 q11EdgeS002G037082F00LogPositive
    q11EdgeS002G037082F00LogDown_exact q11EdgeS002G037082F00LogUp_exact q11EdgeS002G037082F00LogY_exact q11EdgeS002G037082F00LogH0_exact q11EdgeS002G037082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F00LogDown = N3.frac (1150274677141) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082F00LogUp = N3.frac (575137338571) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G037082F00LogY = N3.frac (50763049365) (2249786304917) := rfl
  have hBridge7 : q11EdgeS002G037082F00LogH0 = N3.frac (36549302268012941801081704377494952729066552189374504927284964109219800760131835848318124009512512268964329638762563172065764) (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939) := rfl
  have hBridge8 : q11EdgeS002G037082F00LogP6 = N3.frac (292800915467749118948321665087693351839019857398640410266152293503139715634032505856677008666487840388351668922349513359619140625) (16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1150274677141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150274677140 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2249786304917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2249786304916 rfl
  have hInt15 : (0 : Int) * 2249786304917 ≤ (50763049365 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50763049365 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G037082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50763049365 : Int) * (36549302268012941801081704377494952729066552189374504927284964109219800760131835848318124009512512268964329638762563172065764 : Int) * (82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063 : Int) = (1855354035287447425107182569713112880423946859159566822096202368498577997622036907076249581319075389894604422876636611817505366958439860 : Int) * 2249786304917 * 36543098869576300591865321274692128937861629057093852857473979213918160468160513713712458271687051859431752848564432738737939 := rfl
  have hBridge21 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogH0) = N3.frac (1855354035287447425107182569713112880423946859159566822096202368498577997622036907076249581319075389894604422876636611817505366958439860) (82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1855354035287447425107182569713112880423946859159566822096202368498577997622036907076249581319075389894604422876636611817505366958439860 : Int) * (82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063 : Int) = (3710708070574894850214365139426225760847893718319133644192404736997155995244073814152499162638150779789208845753273223635010733916879720 : Int) * 1 * 82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogH0)) = N3.frac (3710708070574894850214365139426225760847893718319133644192404736997155995244073814152499162638150779789208845753273223635010733916879720) (82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37830013310387515910890670161734776118739429042036124767822639006827700736527004040274333365528564758517082819322245819299055406593770902420779752629846410321637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50763049365 : Int) * (292800915467749118948321665087693351839019857398640410266152293503139715634032505856677008666487840388351668922349513359619140625 : Int) * (37830013310387515910890670161734776118739429042036124767822639006827700736527004040274333365528564758517082819322245819299055406593770902420779752629846410321637 : Int) = (14863467326006540590608909568745574673386478554342443630224541663707850167222454368817146605797455062806136540485364698458073433145751953125 : Int) * 2249786304917 * 16814936257594098751646094831269497833366354926854056135234375367064986152981937496046689722249171574303704395600120467500963566135829455326893190161 := rfl
  have hBridge31 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) = N3.frac (14863467326006540590608909568745574673386478554342443630224541663707850167222454368817146605797455062806136540485364698458073433145751953125) (37830013310387515910890670161734776118739429042036124767822639006827700736527004040274333365528564758517082819322245819299055406593770902420779752629846410321637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2249786304917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (50763049365 : Int) * (50763049365 : Int) * (5061538417792088498376889 : Int) = (2576887180833426903225 : Int) * 2249786304917 * 2249786304917 := rfl
  have hBridge36 : (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) = N3.frac (2576887180833426903225) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G037082F00LogY ^ 2) = (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogY) := pow_two q11EdgeS002G037082F00LogY
  have hBridge38 : (q11EdgeS002G037082F00LogY ^ 2) = N3.frac (2576887180833426903225) (5061538417792088498376889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5061538417792088498376889 - (2576887180833426903225 : Int) * 1) * (5061538417792088498376889 : Int) = (5058961530611255071473664 : Int) * 1 * 5061538417792088498376889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2)) = N3.frac (5058961530611255071473664) (5061538417792088498376889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37830013310387515910890670161734776118739429042036124767822639006827700736527004040274333365528564758517082819322245819299055406593770902420779752629846410321637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5061538417792088498376889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37810753617325101262805218480549227091754561818404968651059422260663729734735415456166282663275596531573561372930101693757417517217497579786274216170778590707712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5058961530611255071473664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14863467326006540590608909568745574673386478554342443630224541663707850167222454368817146605797455062806136540485364698458073433145751953125 : Int) * 5061538417792088498376889 * (37810753617325101262805218480549227091754561818404968651059422260663729734735415456166282663275596531573561372930101693757417517217497579786274216170778590707712 : Int) = (14863467326006540590608909568745574673386478554342443630224541663707850167222454368817146605797455062806136540485364698458073433145751953125 : Int) * 37830013310387515910890670161734776118739429042036124767822639006827700736527004040274333365528564758517082819322245819299055406593770902420779752629846410321637 * (5058961530611255071473664 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) / ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2))) = N3.frac (14863467326006540590608909568745574673386478554342443630224541663707850167222454368817146605797455062806136540485364698458073433145751953125) (37810753617325101262805218480549227091754561818404968651059422260663729734735415456166282663275596531573561372930101693757417517217497579786274216170778590707712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (37810753617325101262805218480549227091754561818404968651059422260663729734735415456166282663275596531573561372930101693757417517217497579786274216170778590707712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18905376808662550631402609240274613545877280909202484325529711130331864867367707728083141331637798265786780686465050846878708758608748789893137108085389295353856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (14863467326006540590608909568745574673386478554342443630224541663707850167222454368817146605797455062806136540485364698458073433145751953125 : Int) * (18905376808662550631402609240274613545877280909202484325529711130331864867367707728083141331637798265786780686465050846878708758608748789893137108085389295353856 : Int) = (14863467326006540590608909568745574673386478554342443630224541663707850167222454368817146605797455062806136540485364698458073433145751953125 : Int) * 1 * 37810753617325101262805218480549227091754561818404968651059422260663729734735415456166282663275596531573561372930101693757417517217497579786274216170778590707712 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) / ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2)))) = N3.frac (14863467326006540590608909568745574673386478554342443630224541663707850167222454368817146605797455062806136540485364698458073433145751953125) (18905376808662550631402609240274613545877280909202484325529711130331864867367707728083141331637798265786780686465050846878708758608748789893137108085389295353856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G037082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G037082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G037082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G037082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((575137338571 : Int) * 1099511627776 - (1150274677141 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G037082F00LogUp - q11EdgeS002G037082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1150274677141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1150274677141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1150274677141 : Int) = (1 : Int) * 1099511627776 * (1150274677141 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G037082F00LogUp - q11EdgeS002G037082F00LogDown) / q11EdgeS002G037082F00LogDown) = N3.frac (1) (1150274677141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18905376808662550631402609240274613545877280909202484325529711130331864867367707728083141331637798265786780686465050846878708758608748789893137108085389295353856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3710708070574894850214365139426225760847893718319133644192404736997155995244073814152499162638150779789208845753273223635010733916879720 : Int) * 18905376808662550631402609240274613545877280909202484325529711130331864867367707728083141331637798265786780686465050846878708758608748789893137108085389295353856 - (14863467326006540590608909568745574673386478554342443630224541663707850167222454368817146605797455062806136540485364698458073433145751953125 : Int) * 82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063) * (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 : Int) = (9386164690183553578799874201292160813541459034051521409930726860498038676550188290846151506197519884385842300027282183784845975821089235098536065043929246362665 : Int) * 82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063 * 18905376808662550631402609240274613545877280909202484325529711130331864867367707728083141331637798265786780686465050846878708758608748789893137108085389295353856 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) / ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2))))) = N3.frac (9386164690183553578799874201292160813541459034051521409930726860498038676550188290846151506197519884385842300027282183784845975821089235098536065043929246362665) (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G037082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9386164690183553578799874201292160813541459034051521409930726860498038676550188290846151506197519884385842300027282183784845975821089235098536065043929246362665 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416) * (99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000 : Int) = (210678601054030290918574452801234306359942435306178067024875703111286683020134577995060042460295831456025417417796998885792269776231339367054079857822590658235332445624598716733 : Int) * 207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) / ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2))))) + ((q11EdgeS002G037082F00LogK : Rat) * L2.lo)) = N3.frac (210678601054030290918574452801234306359942435306178067024875703111286683020134577995060042460295831456025417417796998885792269776231339367054079857822590658235332445624598716733) (99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18905376808662550631402609240274613545877280909202484325529711130331864867367707728083141331637798265786780686465050846878708758608748789893137108085389295353856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3710708070574894850214365139426225760847893718319133644192404736997155995244073814152499162638150779789208845753273223635010733916879720 : Int) * 18905376808662550631402609240274613545877280909202484325529711130331864867367707728083141331637798265786780686465050846878708758608748789893137108085389295353856 + (14863467326006540590608909568745574673386478554342443630224541663707850167222454368817146605797455062806136540485364698458073433145751953125 : Int) * 82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063) * (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 : Int) = (9386164690183553579126870482464304706534855044563924052745229388693572436415128207447724209876413880499819525354826195166580979711767258464613680573135789331415 : Int) * 82214163376000665017967161259102673109895842335797298046691285542157402537304704976017656689287364482624317336512164199275410228810146063 * 18905376808662550631402609240274613545877280909202484325529711130331864867367707728083141331637798265786780686465050846878708758608748789893137108085389295353856 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) / ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2))))) = N3.frac (9386164690183553579126870482464304706534855044563924052745229388693572436415128207447724209876413880499819525354826195166580979711767258464613680573135789331415) (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1150274677141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9386164690183553579126870482464304706534855044563924052745229388693572436415128207447724209876413880499819525354826195166580979711767258464613680573135789331415 : Int) * 1150274677141 + (1 : Int) * 207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416) * (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 : Int) = (9386164690364344436326447471917831854059874776180272856226123671033772757649951208116924147340183121996930495722264737612479512546107054345432089191922685023191 : Int) * 207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 * 1150274677141 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) / ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2))))) + ((q11EdgeS002G037082F00LogUp - q11EdgeS002G037082F00LogDown) / q11EdgeS002G037082F00LogDown)) = N3.frac (9386164690364344436326447471917831854059874776180272856226123671033772757649951208116924147340183121996930495722264737612479512546107054345432089191922685023191) (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G037082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((9386164690364344436326447471917831854059874776180272856226123671033772757649951208116924147340183121996930495722264737612479512546107054345432089191922685023191 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416) * (99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000 : Int) = (210678601054116498717604017995035964614258146254672889380770434194460156408731228778871480153780041276123260521033688404052556726999983937020345256411764046109458653246563098307 : Int) * 207959144895288056945428701643020749004650090001227327580826822433650513541044785008914554648015780923654587551115559315665796344696236688824508188939282248892416 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) / ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2))))) + ((q11EdgeS002G037082F00LogUp - q11EdgeS002G037082F00LogDown) / q11EdgeS002G037082F00LogDown)) + ((q11EdgeS002G037082F00LogK : Rat) * L2.hi)) = N3.frac (210678601054116498717604017995035964614258146254672889380770434194460156408731228778871480153780041276123260521033688404052556726999983937020345256411764046109458653246563098307) (99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2335996234625 : Int) * 99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000 ≤ (210678601054030290918574452801234306359942435306178067024875703111286683020134577995060042460295831456025417417796998885792269776231339367054079857822590658235332445624598716733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61430702516633266128280797367527312605812546759473191344947728313291949892636427788383255057763041775074693106378783844507947568577095941189836473260524965209544061901558775808 rfl
  have hInt114 : (210678601054030290918574452801234306359942435306178067024875703111286683020134577995060042460295831456025417417796998885792269776231339367054079857822590658235332445624598716733 : Int) * 1099511627776 < ((2335996234625 : Int)+1) * 99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37731945157587799843774972382600836905834720582725813582128049900996052856351144409013287800368262452589580895274677285474903624229260817320995449718487642790455938098441224191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) / ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2))))) + ((q11EdgeS002G037082F00LogK : Rat) * L2.lo))) = N3.frac (2335996234625) 1099511627776 := root129_rdn_cert (2335996234625 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2335996234627 : Int)-1) * 99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000 < (210678601054116498717604017995035964614258146254672889380770434194460156408731228778871480153780041276123260521033688404052556726999983937020345256411764046109458653246563098307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57054532280395699542599200508133085084412305055045148579721319378726046753988983400613200448535327573838125532610703611009061880562728993086490142062639093297339297023479775231 rfl
  have hInt118 : (210678601054116498717604017995035964614258146254672889380770434194460156408731228778871480153780041276123260521033688404052556726999983937020345256411764046109458653246563098307 : Int) * 1099511627776 ≤ (2335996234627 : Int) * 99162647674221065972055769750128149511647267342199004927075778214288002748987572197396542858131304227664274001653461129982851192806356758510831922979012608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42108115393825366429456569241995064427234962287153856347354458835561955994998588796783342409595976653826148469042757518973789312243627765424341780916373514702660702976520224768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) / ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2))))) + ((q11EdgeS002G037082F00LogUp - q11EdgeS002G037082F00LogDown) / q11EdgeS002G037082F00LogDown)) + ((q11EdgeS002G037082F00LogK : Rat) * L2.hi))) = N3.frac (2335996234627) 1099511627776 := root129_rup_cert (2335996234627 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G037082F00LogPositive.lo = N3.frac (2335996234625) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G037082F00LogPositive.hi = N3.frac (2335996234627) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2335996234625 : Int) * 1099511627776 = (2335996234625 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) / ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2))))) + ((q11EdgeS002G037082F00LogK : Rat) * L2.lo))) = q11EdgeS002G037082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2335996234627 : Int) * 1099511627776 = (2335996234627 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082F00LogY * q11EdgeS002G037082F00LogP6) / ((1 : Rat) - (q11EdgeS002G037082F00LogY ^ 2))))) + ((q11EdgeS002G037082F00LogUp - q11EdgeS002G037082F00LogDown) / q11EdgeS002G037082F00LogDown)) + ((q11EdgeS002G037082F00LogK : Rat) * L2.hi))) = q11EdgeS002G037082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G037082F00LogValue : QI := ⟨((2335996234625 : Rat) / 1099511627776), ((2335996234627 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082F00LogValue_exact : logI q11EdgeS002G037082F00LogArgument = q11EdgeS002G037082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082F00LogArgument q11EdgeS002G037082F00LogK q11EdgeS002G037082F00LogPositive q11EdgeS002G037082F00LogValue q11EdgeS002G037082F00LogK_exact q11EdgeS002G037082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F00LogArgument = N3.frac (212664920261711085535956319826065273525608601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (212664920261711085535956319826065273525608601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212664920261711085535956319826065273525608600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082F00LogPositive.lo = N3.frac (2335996234625) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G037082F00LogPositive.hi = N3.frac (2335996234627) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G037082F00LogValue.lo = N3.frac (2335996234625) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G037082F00LogValue.hi = N3.frac (2335996234627) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2335996234625 : Int) * 1099511627776 = (2335996234625 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G037082F00LogPositive.lo = q11EdgeS002G037082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2335996234627 : Int) * 1099511627776 = (2335996234627 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G037082F00LogPositive.hi = q11EdgeS002G037082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082F00AtanMagnitude : Rat := ((14546282406140224346949 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082F00AtanReduced : Rat := ((1034692428950000000000 : Rat) / 14546282406140224346949)
def q11EdgeS002G037082F00AtanRatio : Rat := ((1034692428950000000000 : Rat) / 14546282406140224346949)
def q11EdgeS002G037082F00AtanDown : Rat := ((78209423207 : Rat) / 1099511627776)
def q11EdgeS002G037082F00AtanUp : Rat := ((9776177901 : Rat) / 137438953472)
def q11EdgeS002G037082F00AtanIndex : Nat := 0
theorem q11EdgeS002G037082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082F00AtanArgument = q11EdgeS002G037082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082F00AtanArgument = N3.frac (14546282406140224346949) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (14546282406140224346949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14546282406140224346949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082F00AtanMagnitude = N3.frac (14546282406140224346949) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14546282406140224346949 : Int) * 1034692428950000000000 = (14546282406140224346949 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082F00AtanArgument = q11EdgeS002G037082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082F00AtanMagnitude = q11EdgeS002G037082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G037082F00AtanMagnitude = N3.frac (14546282406140224346949) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (14546282406140224346949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13511589977190224346948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14546282406140224346949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14546282406140224346949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (14546282406140224346949 : Int) = (1034692428950000000000 : Int) * 1 * (14546282406140224346949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082F00AtanMagnitude) = N3.frac (1034692428950000000000) (14546282406140224346949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082F00AtanReduced = N3.frac (1034692428950000000000) (14546282406140224346949) := rfl
  have hInt14 : (14546282406140224346949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14546282406140224346949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 14546282406140224346949 = (1034692428950000000000 : Int) * 14546282406140224346949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082F00AtanMagnitude) = q11EdgeS002G037082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082F00AtanIndex_exact : atIdx q11EdgeS002G037082F00AtanReduced = q11EdgeS002G037082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G037082F00AtanReduced = N3.frac (1034692428950000000000) (14546282406140224346949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14546282406140224346949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14546282406140224346948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1034692428950000000000 : Int) * 8 < (1 : Int) * 14546282406140224346949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6268742974540224346948 rfl
  have hBridge13 : q11EdgeS002G037082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G037082F00AtanIndex]
theorem q11EdgeS002G037082F00AtanRatio_exact : (q11EdgeS002G037082F00AtanReduced - (q11EdgeS002G037082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082F00AtanReduced * ((q11EdgeS002G037082F00AtanIndex : Rat) / 4)) = q11EdgeS002G037082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G037082F00AtanReduced = N3.frac (1034692428950000000000) (14546282406140224346949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G037082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G037082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G037082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14546282406140224346949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14546282406140224346949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 1 - (0 : Int) * 14546282406140224346949) * (14546282406140224346949 : Int) = (1034692428950000000000 : Int) * 14546282406140224346949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G037082F00AtanReduced - ((q11EdgeS002G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1034692428950000000000) (14546282406140224346949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14546282406140224346949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14546282406140224346949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G037082F00AtanReduced * ((q11EdgeS002G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082F00AtanReduced * ((q11EdgeS002G037082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14546282406140224346949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14546282406140224346949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1034692428950000000000 : Int) * 1 * (14546282406140224346949 : Int) = (1034692428950000000000 : Int) * 14546282406140224346949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082F00AtanReduced - ((q11EdgeS002G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082F00AtanReduced * ((q11EdgeS002G037082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1034692428950000000000) (14546282406140224346949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082F00AtanRatio = N3.frac (1034692428950000000000) (14546282406140224346949) := rfl
  have hInt35 : (14546282406140224346949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14546282406140224346949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1034692428950000000000 : Int) * 14546282406140224346949 = (1034692428950000000000 : Int) * 14546282406140224346949 := rfl
  have hBridge38 : ((q11EdgeS002G037082F00AtanReduced - ((q11EdgeS002G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082F00AtanReduced * ((q11EdgeS002G037082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082F00AtanDown_exact : rdn q11EdgeS002G037082F00AtanRatio = q11EdgeS002G037082F00AtanDown := by
  have hBridge1 : q11EdgeS002G037082F00AtanRatio = N3.frac (1034692428950000000000) (14546282406140224346949) := rfl
  have hInt2 : 0 < (14546282406140224346949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78209423207 : Int) * 14546282406140224346949 ≤ (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11958665178740459754557 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 < ((78209423207 : Int)+1) * 14546282406140224346949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2587617227399764592391 rfl
  have hBridge5 : (rdn q11EdgeS002G037082F00AtanRatio) = N3.frac (78209423207) 1099511627776 := root129_rdn_cert (78209423207 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78209423207 : Int) * 1099511627776 = (78209423207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082F00AtanRatio) = q11EdgeS002G037082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082F00AtanUp_exact : rup q11EdgeS002G037082F00AtanRatio = q11EdgeS002G037082F00AtanUp := by
  have hBridge1 : q11EdgeS002G037082F00AtanRatio = N3.frac (1034692428950000000000) (14546282406140224346949) := rfl
  have hInt2 : 0 < (14546282406140224346949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78209423208 : Int)-1) * 14546282406140224346949 < (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11958665178740459754556 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 ≤ (78209423208 : Int) * 14546282406140224346949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2587617227399764592392 rfl
  have hBridge5 : (rup q11EdgeS002G037082F00AtanRatio) = N3.frac (78209423208) 1099511627776 := root129_rup_cert (78209423208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082F00AtanUp = N3.frac (9776177901) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78209423208 : Int) * 137438953472 = (9776177901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082F00AtanRatio) = q11EdgeS002G037082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082F00AtanH0 : Rat := ((8932451142640790534077639245742809559020926212903605997514115636415465387175859921593282844722866170956506293079449102807733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G037082F00AtanH1 : Rat := ((2459602529970368933847452979989708814810776320651341283374921064713081544950292132497495859508088443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G037082F00AtanH2 : Rat := ((1220017261992455763941850457497535973478059636772453739941568062325103056213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G037082F00AtanH3 : Rat := ((144121630882561178126721781488362488583099561529439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G037082F00AtanH4 : Rat := ((13243133590855576250284295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G037082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082F00AtanP1 : Rat := ((6116713878371630164849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G037082F00AtanP2 : Rat := ((37414188669864109657768721128269694915192801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G037082F00AtanP3 : Rat := ((228851887084972401020860954150144263821000614917856315710248052049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G037082F00AtanP4 : Rat := ((1399821513824187915094674593220507006494733312575515761464876997991679908123651002225601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G037082F00AtanP5 : Rat := ((8562307680851594972281141455536067455343120423570566435762681510373076623040857271528376119823522165518099249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G037082F00AtanP6 : Rat := ((52373186222352957640309820379012003918336166498773669818820177818699790436453617002686814502408699712256461255698974309399013098401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G037082F00AtanH6_exact : hsum (-q11EdgeS002G037082F00AtanDown ^ 2) 6 0 = q11EdgeS002G037082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge8 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (-6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082F00AtanH5_exact : hsum (-q11EdgeS002G037082F00AtanDown ^ 2) 5 1 = q11EdgeS002G037082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge8 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (-6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6116713878371630164849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH6)) = q11EdgeS002G037082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F00AtanDown ^ 2) 5 0 q11EdgeS002G037082F00AtanH6 q11EdgeS002G037082F00AtanH5 q11EdgeS002G037082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_62eb9f7a1d97ae45 : q11EdgeS002G037082F00AtanH4 = N3.frac (13243133590855576250284295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanH4_exact : hsum (-q11EdgeS002G037082F00AtanDown ^ 2) 4 2 = q11EdgeS002G037082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge8 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (-6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F00AtanH4 = N3.frac (13243133590855576250284295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62eb9f7a1d97ae45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6116713878371630164849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6116713878371630164849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH5) = N3.frac (-6116713878371630164849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6116713878371630164849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13243133590855576250284295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH5)) = N3.frac (13243133590855576250284295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13243133590855576250284295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13243133590855576250284295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH5)) = q11EdgeS002G037082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F00AtanDown ^ 2) 4 1 q11EdgeS002G037082F00AtanH5 q11EdgeS002G037082F00AtanH4 q11EdgeS002G037082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cb2949847114f421 : q11EdgeS002G037082F00AtanH3 = N3.frac (144121630882561178126721781488362488583099561529439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanH3_exact : hsum (-q11EdgeS002G037082F00AtanDown ^ 2) 3 3 = q11EdgeS002G037082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge8 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (-6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F00AtanH3 = N3.frac (144121630882561178126721781488362488583099561529439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb2949847114f421
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F00AtanH4 = N3.frac (13243133590855576250284295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62eb9f7a1d97ae45
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6116713878371630164849 : Int) * (13243133590855576250284295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-81004459028315825063288135792790051833965746455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH4) = N3.frac (-81004459028315825063288135792790051833965746455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-81004459028315825063288135792790051833965746455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144121630882561178126721781488362488583099561529439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH4)) = N3.frac (144121630882561178126721781488362488583099561529439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144121630882561178126721781488362488583099561529439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144121630882561178126721781488362488583099561529439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH4)) = q11EdgeS002G037082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F00AtanDown ^ 2) 3 2 q11EdgeS002G037082F00AtanH4 q11EdgeS002G037082F00AtanH3 q11EdgeS002G037082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c01d96603ff80dbf : q11EdgeS002G037082F00AtanH2 = N3.frac (1220017261992455763941850457497535973478059636772453739941568062325103056213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanH2_exact : hsum (-q11EdgeS002G037082F00AtanDown ^ 2) 2 4 = q11EdgeS002G037082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge8 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (-6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F00AtanH2 = N3.frac (1220017261992455763941850457497535973478059636772453739941568062325103056213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c01d96603ff80dbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F00AtanH3 = N3.frac (144121630882561178126721781488362488583099561529439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb2949847114f421
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6116713878371630164849 : Int) * (144121630882561178126721781488362488583099561529439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-881550779792915291874942103461311598077340752470039607341007034136489711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH3) = N3.frac (-881550779792915291874942103461311598077340752470039607341007034136489711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-881550779792915291874942103461311598077340752470039607341007034136489711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220017261992455763941850457497535973478059636772453739941568062325103056213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH3)) = N3.frac (1220017261992455763941850457497535973478059636772453739941568062325103056213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220017261992455763941850457497535973478059636772453739941568062325103056213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220017261992455763941850457497535973478059636772453739941568062325103056213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH3)) = q11EdgeS002G037082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F00AtanDown ^ 2) 2 3 q11EdgeS002G037082F00AtanH3 q11EdgeS002G037082F00AtanH2 q11EdgeS002G037082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0fac6d13369c1d3c : q11EdgeS002G037082F00AtanH1 = N3.frac (2459602529970368933847452979989708814810776320651341283374921064713081544950292132497495859508088443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanH1_exact : hsum (-q11EdgeS002G037082F00AtanDown ^ 2) 1 5 = q11EdgeS002G037082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge8 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (-6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F00AtanH1 = N3.frac (2459602529970368933847452979989708814810776320651341283374921064713081544950292132497495859508088443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0fac6d13369c1d3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F00AtanH2 = N3.frac (1220017261992455763941850457497535973478059636772453739941568062325103056213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c01d96603ff80dbf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6116713878371630164849 : Int) * (1220017261992455763941850457497535973478059636772453739941568062325103056213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7462496518282211318797090636123877555347402670592665913911992321582238326347702779025350903656837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH2) = N3.frac (-7462496518282211318797090636123877555347402670592665913911992321582238326347702779025350903656837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7462496518282211318797090636123877555347402670592665913911992321582238326347702779025350903656837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459602529970368933847452979989708814810776320651341283374921064713081544950292132497495859508088443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH2)) = N3.frac (2459602529970368933847452979989708814810776320651341283374921064713081544950292132497495859508088443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459602529970368933847452979989708814810776320651341283374921064713081544950292132497495859508088443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459602529970368933847452979989708814810776320651341283374921064713081544950292132497495859508088443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH2)) = q11EdgeS002G037082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F00AtanDown ^ 2) 1 4 q11EdgeS002G037082F00AtanH2 q11EdgeS002G037082F00AtanH1 q11EdgeS002G037082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1cadf5c2536ed54a : q11EdgeS002G037082F00AtanH0 = N3.frac (8932451142640790534077639245742809559020926212903605997514115636415465387175859921593282844722866170956506293079449102807733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanH0_exact : hsum (-q11EdgeS002G037082F00AtanDown ^ 2) 0 6 = q11EdgeS002G037082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge8 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (-6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F00AtanH0 = N3.frac (8932451142640790534077639245742809559020926212903605997514115636415465387175859921593282844722866170956506293079449102807733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1cadf5c2536ed54a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F00AtanH1 = N3.frac (2459602529970368933847452979989708814810776320651341283374921064713081544950292132497495859508088443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0fac6d13369c1d3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6116713878371630164849 : Int) * (2459602529970368933847452979989708814810776320651341283374921064713081544950292132497495859508088443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15044684930347729080120685247626585531504359249653474444119033997878623112494817798438304392811414968898197806120961740107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH1) = N3.frac (-15044684930347729080120685247626585531504359249653474444119033997878623112494817798438304392811414968898197806120961740107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15044684930347729080120685247626585531504359249653474444119033997878623112494817798438304392811414968898197806120961740107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932451142640790534077639245742809559020926212903605997514115636415465387175859921593282844722866170956506293079449102807733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH1)) = N3.frac (8932451142640790534077639245742809559020926212903605997514115636415465387175859921593282844722866170956506293079449102807733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932451142640790534077639245742809559020926212903605997514115636415465387175859921593282844722866170956506293079449102807733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932451142640790534077639245742809559020926212903605997514115636415465387175859921593282844722866170956506293079449102807733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082F00AtanDown ^ 2)) * q11EdgeS002G037082F00AtanH1)) = q11EdgeS002G037082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F00AtanDown ^ 2) 0 5 q11EdgeS002G037082F00AtanH1 q11EdgeS002G037082F00AtanH0 q11EdgeS002G037082F00AtanH1_exact hBridge33
theorem q11EdgeS002G037082F00AtanP0_exact : (q11EdgeS002G037082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G037082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8e9153143f6851a6 : q11EdgeS002G037082F00AtanP1 = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanP1_exact : (q11EdgeS002G037082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G037082F00AtanP1 = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e9153143f6851a6
  have hBridge2 : q11EdgeS002G037082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge10 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6116713878371630164849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F00AtanP0 * (q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6116713878371630164849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6116713878371630164849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F00AtanP0 * (q11EdgeS002G037082F00AtanDown ^ 2)) = q11EdgeS002G037082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00AtanDown ^ 2) 0 q11EdgeS002G037082F00AtanP0 q11EdgeS002G037082F00AtanP1 q11EdgeS002G037082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_13b189e84e865fc0 : q11EdgeS002G037082F00AtanP2 = N3.frac (37414188669864109657768721128269694915192801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanP2_exact : (q11EdgeS002G037082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G037082F00AtanP2 = N3.frac (37414188669864109657768721128269694915192801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13b189e84e865fc0
  have hBridge2 : q11EdgeS002G037082F00AtanP1 = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e9153143f6851a6
  have hBridge3 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge10 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6116713878371630164849 : Int) * (6116713878371630164849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (37414188669864109657768721128269694915192801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F00AtanP1 * (q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (37414188669864109657768721128269694915192801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37414188669864109657768721128269694915192801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (37414188669864109657768721128269694915192801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F00AtanP1 * (q11EdgeS002G037082F00AtanDown ^ 2)) = q11EdgeS002G037082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00AtanDown ^ 2) 1 q11EdgeS002G037082F00AtanP1 q11EdgeS002G037082F00AtanP2 q11EdgeS002G037082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab04fb1cd69e582d : q11EdgeS002G037082F00AtanP3 = N3.frac (228851887084972401020860954150144263821000614917856315710248052049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanP3_exact : (q11EdgeS002G037082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G037082F00AtanP3 = N3.frac (228851887084972401020860954150144263821000614917856315710248052049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab04fb1cd69e582d
  have hBridge2 : q11EdgeS002G037082F00AtanP2 = N3.frac (37414188669864109657768721128269694915192801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13b189e84e865fc0
  have hBridge3 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge10 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37414188669864109657768721128269694915192801 : Int) * (6116713878371630164849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (228851887084972401020860954150144263821000614917856315710248052049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F00AtanP2 * (q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (228851887084972401020860954150144263821000614917856315710248052049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228851887084972401020860954150144263821000614917856315710248052049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (228851887084972401020860954150144263821000614917856315710248052049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F00AtanP2 * (q11EdgeS002G037082F00AtanDown ^ 2)) = q11EdgeS002G037082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00AtanDown ^ 2) 2 q11EdgeS002G037082F00AtanP2 q11EdgeS002G037082F00AtanP3 q11EdgeS002G037082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4eb855d4b325ac8e : q11EdgeS002G037082F00AtanP4 = N3.frac (1399821513824187915094674593220507006494733312575515761464876997991679908123651002225601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanP4_exact : (q11EdgeS002G037082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G037082F00AtanP4 = N3.frac (1399821513824187915094674593220507006494733312575515761464876997991679908123651002225601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4eb855d4b325ac8e
  have hBridge2 : q11EdgeS002G037082F00AtanP3 = N3.frac (228851887084972401020860954150144263821000614917856315710248052049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab04fb1cd69e582d
  have hBridge3 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge10 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228851887084972401020860954150144263821000614917856315710248052049 : Int) * (6116713878371630164849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1399821513824187915094674593220507006494733312575515761464876997991679908123651002225601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F00AtanP3 * (q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (1399821513824187915094674593220507006494733312575515761464876997991679908123651002225601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1399821513824187915094674593220507006494733312575515761464876997991679908123651002225601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1399821513824187915094674593220507006494733312575515761464876997991679908123651002225601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F00AtanP3 * (q11EdgeS002G037082F00AtanDown ^ 2)) = q11EdgeS002G037082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00AtanDown ^ 2) 3 q11EdgeS002G037082F00AtanP3 q11EdgeS002G037082F00AtanP4 q11EdgeS002G037082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_46ca6ff611da3801 : q11EdgeS002G037082F00AtanP5 = N3.frac (8562307680851594972281141455536067455343120423570566435762681510373076623040857271528376119823522165518099249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanP5_exact : (q11EdgeS002G037082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G037082F00AtanP5 = N3.frac (8562307680851594972281141455536067455343120423570566435762681510373076623040857271528376119823522165518099249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46ca6ff611da3801
  have hBridge2 : q11EdgeS002G037082F00AtanP4 = N3.frac (1399821513824187915094674593220507006494733312575515761464876997991679908123651002225601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4eb855d4b325ac8e
  have hBridge3 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge10 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1399821513824187915094674593220507006494733312575515761464876997991679908123651002225601 : Int) * (6116713878371630164849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8562307680851594972281141455536067455343120423570566435762681510373076623040857271528376119823522165518099249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F00AtanP4 * (q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (8562307680851594972281141455536067455343120423570566435762681510373076623040857271528376119823522165518099249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8562307680851594972281141455536067455343120423570566435762681510373076623040857271528376119823522165518099249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8562307680851594972281141455536067455343120423570566435762681510373076623040857271528376119823522165518099249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F00AtanP4 * (q11EdgeS002G037082F00AtanDown ^ 2)) = q11EdgeS002G037082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00AtanDown ^ 2) 4 q11EdgeS002G037082F00AtanP4 q11EdgeS002G037082F00AtanP5 q11EdgeS002G037082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1aa22b766402c7dc : q11EdgeS002G037082F00AtanP6 = N3.frac (52373186222352957640309820379012003918336166498773669818820177818699790436453617002686814502408699712256461255698974309399013098401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanP6_exact : (q11EdgeS002G037082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G037082F00AtanP6 = N3.frac (52373186222352957640309820379012003918336166498773669818820177818699790436453617002686814502408699712256461255698974309399013098401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1aa22b766402c7dc
  have hBridge2 : q11EdgeS002G037082F00AtanP5 = N3.frac (8562307680851594972281141455536067455343120423570566435762681510373076623040857271528376119823522165518099249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46ca6ff611da3801
  have hBridge3 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78209423207 : Int) * (78209423207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6116713878371630164849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F00AtanDown ^ 2) = (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanDown) := pow_two q11EdgeS002G037082F00AtanDown
  have hBridge10 : (q11EdgeS002G037082F00AtanDown ^ 2) = N3.frac (6116713878371630164849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8562307680851594972281141455536067455343120423570566435762681510373076623040857271528376119823522165518099249 : Int) * (6116713878371630164849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (52373186222352957640309820379012003918336166498773669818820177818699790436453617002686814502408699712256461255698974309399013098401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F00AtanP5 * (q11EdgeS002G037082F00AtanDown ^ 2)) = N3.frac (52373186222352957640309820379012003918336166498773669818820177818699790436453617002686814502408699712256461255698974309399013098401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52373186222352957640309820379012003918336166498773669818820177818699790436453617002686814502408699712256461255698974309399013098401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (52373186222352957640309820379012003918336166498773669818820177818699790436453617002686814502408699712256461255698974309399013098401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F00AtanP5 * (q11EdgeS002G037082F00AtanDown ^ 2)) = q11EdgeS002G037082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F00AtanDown ^ 2) 5 q11EdgeS002G037082F00AtanP5 q11EdgeS002G037082F00AtanP6 q11EdgeS002G037082F00AtanP5_exact hBridge19
def q11EdgeS002G037082F00AtanSeries : QI := ⟨((10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273 : Rat) / (45045 * 2 ^ 520)), ((10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G037082F00AtanShifted : QI := ⟨((10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273 : Rat) / (45045 * 2 ^ 520)), ((10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G037082F00AtanPositive : QI := ⟨((4422861990216617197004194818677423324286478239987580542973102665675389974234600558178301516453107251821147851310425030788241480293004032858995376948952080231424053801165530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4422861990219299836126842669101633482603066967913424297251743469483663042281028113840778006491159665504428643959762818589727270233108985561964613335778362658978632444219218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G037082F00AtanValue : QI := ⟨((1649030907489 : Rat) / 1099511627776), ((1649030907491 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e1bad4280938cb15 : q11EdgeS002G037082F00AtanSeries.lo = N3.frac (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e2b9d24e202bc19 : q11EdgeS002G037082F00AtanSeries.hi = N3.frac (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanSeries_exact : atser q11EdgeS002G037082F00AtanRatio = q11EdgeS002G037082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082F00AtanRatio q11EdgeS002G037082F00AtanDown q11EdgeS002G037082F00AtanUp q11EdgeS002G037082F00AtanH0 q11EdgeS002G037082F00AtanP6 q11EdgeS002G037082F00AtanSeries
    q11EdgeS002G037082F00AtanDown_exact q11EdgeS002G037082F00AtanUp_exact q11EdgeS002G037082F00AtanH0_exact q11EdgeS002G037082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F00AtanDown = N3.frac (78209423207) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082F00AtanUp = N3.frac (9776177901) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G037082F00AtanH0 = N3.frac (8932451142640790534077639245742809559020926212903605997514115636415465387175859921593282844722866170956506293079449102807733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1cadf5c2536ed54a
  have hBridge7 : q11EdgeS002G037082F00AtanP6 = N3.frac (52373186222352957640309820379012003918336166498773669818820177818699790436453617002686814502408699712256461255698974309399013098401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1aa22b766402c7dc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (78209423207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78209423207 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G037082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (78209423207 : Int) * (8932451142640790534077639245742809559020926212903605997514115636415465387175859921593282844722866170956506293079449102807733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (698601851690644310460717643165771665878672662754097905755964859764753272945496939142038895731383506994361012665609410155906442149259731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanH0) = N3.frac (698601851690644310460717643165771665878672662754097905755964859764753272945496939142038895731383506994361012665609410155906442149259731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (78209423207 : Int) * (52373186222352957640309820379012003918336166498773669818820177818699790436453617002686814502408699712256461255698974309399013098401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4096076685963024067419134824620302954982295512996605389368590300453686028726812172389023931497587116674444703267159722359607973240980143992007 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanP6) = N3.frac (4096076685963024067419134824620302954982295512996605389368590300453686028726812172389023931497587116674444703267159722359607973240980143992007) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4096076685963024067419134824620302954982295512996605389368590300453686028726812172389023931497587116674444703267159722359607973240980143992007 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4096076685963024067419134824620302954982295512996605389368590300453686028726812172389023931497587116674444703267159722359607973240980143992007 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanP6) / (13 : Rat)) = N3.frac (4096076685963024067419134824620302954982295512996605389368590300453686028726812172389023931497587116674444703267159722359607973240980143992007) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((698601851690644310460717643165771665878672662754097905755964859764753272945496939142038895731383506994361012665609410155906442149259731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4096076685963024067419134824620302954982295512996605389368590300453686028726812172389023931497587116674444703267159722359607973240980143992007 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanH0) - ((q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanP6) / (13 : Rat))) = N3.frac (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((698601851690644310460717643165771665878672662754097905755964859764753272945496939142038895731383506994361012665609410155906442149259731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4096076685963024067419134824620302954982295512996605389368590300453686028726812172389023931497587116674444703267159722359607973240980143992007 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10979251609812341426690842339788404492165425898111529848872843746078325444266426586263545013978582122031844932350341804940086414984865124713822088269640771686783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanH0) + ((q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanP6) / (13 : Rat))) = N3.frac (10979251609812341426690842339788404492165425898111529848872843746078325444266426586263545013978582122031844932350341804940086414984865124713822088269640771686783) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9776177901 : Int) * 1099511627776 - (78209423207 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G037082F00AtanUp - q11EdgeS002G037082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10979251609812341426690842339788404492165425898111529848872843746078325444266426586263545013978582122031844932350341804940086414984865124713822088269640771686783 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanH0) + ((q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G037082F00AtanUp - q11EdgeS002G037082F00AtanDown)) = N3.frac (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G037082F00AtanSeries.lo = N3.frac (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1bad4280938cb15
  have hBridge52 : q11EdgeS002G037082F00AtanSeries.hi = N3.frac (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e2b9d24e202bc19
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanH0) - ((q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanP6) / (13 : Rat))) = q11EdgeS002G037082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanH0) + ((q11EdgeS002G037082F00AtanDown * q11EdgeS002G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G037082F00AtanUp - q11EdgeS002G037082F00AtanDown)) = q11EdgeS002G037082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8e39cac8028271d6 : q11EdgeS002G037082F00AtanShifted.lo = N3.frac (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_177b83fc03a0a582 : q11EdgeS002G037082F00AtanShifted.hi = N3.frac (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanShifted_exact : atanS q11EdgeS002G037082F00AtanReduced = q11EdgeS002G037082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082F00AtanReduced q11EdgeS002G037082F00AtanRatio q11EdgeS002G037082F00AtanIndex q11EdgeS002G037082F00AtanSeries q11EdgeS002G037082F00AtanShifted
    q11EdgeS002G037082F00AtanIndex_exact q11EdgeS002G037082F00AtanRatio_exact q11EdgeS002G037082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F00AtanSeries.lo = N3.frac (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1bad4280938cb15
  have hBridge5 : q11EdgeS002G037082F00AtanSeries.hi = N3.frac (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e2b9d24e202bc19
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G037082F00AtanSeries.lo) = N3.frac (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G037082F00AtanSeries.hi) = N3.frac (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G037082F00AtanShifted.lo = N3.frac (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e39cac8028271d6
  have hBridge17 : q11EdgeS002G037082F00AtanShifted.hi = N3.frac (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_177b83fc03a0a582
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G037082F00AtanSeries.lo) = q11EdgeS002G037082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G037082F00AtanSeries.hi) = q11EdgeS002G037082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G037082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2f3f31aed661c71b : q11EdgeS002G037082F00AtanPositive.lo = N3.frac (4422861990216617197004194818677423324286478239987580542973102665675389974234600558178301516453107251821147851310425030788241480293004032858995376948952080231424053801165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16727a05ec13979c : q11EdgeS002G037082F00AtanPositive.hi = N3.frac (4422861990219299836126842669101633482603066967913424297251743469483663042281028113840778006491159665504428643959762818589727270233108985561964613335778362658978632444219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F00AtanPositive_exact : atanP q11EdgeS002G037082F00AtanMagnitude = q11EdgeS002G037082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082F00AtanMagnitude q11EdgeS002G037082F00AtanReduced q11EdgeS002G037082F00AtanShifted q11EdgeS002G037082F00AtanPositive
    q11EdgeS002G037082F00AtanReduced_exact q11EdgeS002G037082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F00AtanMagnitude = N3.frac (14546282406140224346949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (14546282406140224346949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13511589977190224346948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082F00AtanShifted.lo = N3.frac (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e39cac8028271d6
  have hBridge24 : q11EdgeS002G037082F00AtanShifted.hi = N3.frac (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_177b83fc03a0a582
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10979251609952960590139826209850988539381459074353975452209187371568776169512751456238681356336901310444339928191236209052450176313190578778295629081262612664703 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4422861990216617197004194818677423324286478239987580542973102665675389974234600558178301516453107251821147851310425030788241480293004032858995376948952080231424053801165530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082F00AtanShifted.hi) = N3.frac (4422861990216617197004194818677423324286478239987580542973102665675389974234600558178301516453107251821147851310425030788241480293004032858995376948952080231424053801165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10979251609812313040879408616031617277561091279412051821564938679602977119935644442219365937170227466095999654071623251038292773567989172630567528277242907078273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4422861990219299836126842669101633482603066967913424297251743469483663042281028113840778006491159665504428643959762818589727270233108985561964613335778362658978632444219218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082F00AtanShifted.lo) = N3.frac (4422861990219299836126842669101633482603066967913424297251743469483663042281028113840778006491159665504428643959762818589727270233108985561964613335778362658978632444219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082F00AtanPositive.lo = N3.frac (4422861990216617197004194818677423324286478239987580542973102665675389974234600558178301516453107251821147851310425030788241480293004032858995376948952080231424053801165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f3f31aed661c71b
  have hBridge46 : q11EdgeS002G037082F00AtanPositive.hi = N3.frac (4422861990219299836126842669101633482603066967913424297251743469483663042281028113840778006491159665504428643959762818589727270233108985561964613335778362658978632444219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16727a05ec13979c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4422861990216617197004194818677423324286478239987580542973102665675389974234600558178301516453107251821147851310425030788241480293004032858995376948952080231424053801165530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4422861990216617197004194818677423324286478239987580542973102665675389974234600558178301516453107251821147851310425030788241480293004032858995376948952080231424053801165530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082F00AtanShifted.hi) = q11EdgeS002G037082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4422861990219299836126842669101633482603066967913424297251743469483663042281028113840778006491159665504428643959762818589727270233108985561964613335778362658978632444219218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4422861990219299836126842669101633482603066967913424297251743469483663042281028113840778006491159665504428643959762818589727270233108985561964613335778362658978632444219218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082F00AtanShifted.lo) = q11EdgeS002G037082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082F00AtanValue_exact : atanI q11EdgeS002G037082F00AtanArgument = q11EdgeS002G037082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082F00AtanArgument q11EdgeS002G037082F00AtanMagnitude q11EdgeS002G037082F00AtanPositive q11EdgeS002G037082F00AtanValue
    q11EdgeS002G037082F00AtanMagnitude_exact q11EdgeS002G037082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F00AtanArgument = N3.frac (14546282406140224346949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (14546282406140224346949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14546282406140224346949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082F00AtanPositive.lo = N3.frac (4422861990216617197004194818677423324286478239987580542973102665675389974234600558178301516453107251821147851310425030788241480293004032858995376948952080231424053801165530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f3f31aed661c71b
  have hBridge10 : q11EdgeS002G037082F00AtanPositive.hi = N3.frac (4422861990219299836126842669101633482603066967913424297251743469483663042281028113840778006491159665504428643959762818589727270233108985561964613335778362658978632444219218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16727a05ec13979c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1649030907489 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4422861990216617197004194818677423324286478239987580542973102665675389974234600558178301516453107251821147851310425030788241480293004032858995376948952080231424053801165530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 987534072318236127087125269887309540743088623213983963840931093639630452954295052283637422604242826316322933354053245265527561830631594135734450009521403840112748749737951232 rfl
  have hInt13 : (4422861990216617197004194818677423324286478239987580542973102665675389974234600558178301516453107251821147851310425030788241480293004032858995376948952080231424053801165530557 : Int) * 1099511627776 < ((1649030907489 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1961463526335398083607757327984674535488884196066213105004566099878176484226676254210700603572164228860910880376465622706676264591556556466009220495747434559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G037082F00AtanPositive.lo) = N3.frac (1649030907489) 1099511627776 := root129_rdn_cert (1649030907489 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1649030907491 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4422861990219299836126842669101633482603066967913424297251743469483663042281028113840778006491159665504428643959762818589727270233108985561964613335778362658978632444219218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 988129382142720443542925961802461649788770289085101759042814763350997583883695350859356946137635813088015753702051625671325826129639571665085373963492124345878453218101428223 rfl
  have hInt17 : (4422861990219299836126842669101633482603066967913424297251743469483663042281028113840778006491159665504428643959762818589727270233108985561964613335778362658978632444219218499 : Int) * 1099511627776 ≤ (1649030907491 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1960868216510913767151956636069522426443202530195095309802682430166809353297275955634981080038771242089218060028467242300878000292548578936658296541776714054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G037082F00AtanPositive.hi) = N3.frac (1649030907491) 1099511627776 := root129_rup_cert (1649030907491 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082F00AtanValue.lo = N3.frac (1649030907489) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G037082F00AtanValue.hi = N3.frac (1649030907491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649030907489 : Int) * 1099511627776 = (1649030907489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082F00AtanPositive.lo) = q11EdgeS002G037082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649030907491 : Int) * 1099511627776 = (1649030907491 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082F00AtanPositive.hi) = q11EdgeS002G037082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082F00 : EV := ⟨⟨((67014348389 : Rat) / 137438953472), ((536114787117 : Rat) / 1099511627776)⟩, ⟨((2335996234625 : Rat) / 2199023255552), ((2335996234627 : Rat) / 2199023255552)⟩, ⟨((1649030907489 : Rat) / 1099511627776), ((1649030907491 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G037082F00AtU_exact : edge q11EdgeS002G037082F00U q11EdgeS002G037082Y = q11EdgeS002G037082F00 := by
  refine q11Edge082_exact q11EdgeS002G037082F00U q11EdgeS002G037082Y q11EdgeS002G037082F00LogArgument q11EdgeS002G037082F00AtanArgument q11EdgeS002G037082F00LogValue q11EdgeS002G037082F00AtanValue q11EdgeS002G037082F00
    q11EdgeS002G037082F00LogArgument_exact q11EdgeS002G037082F00AtanArgument_exact q11EdgeS002G037082F00LogValue_exact q11EdgeS002G037082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F00U = N3.frac (14546282406140224346949) (5040830206232774005000) := rfl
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
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (14546282406140224346949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14546282406140224346949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082F00LogValue.lo = N3.frac (2335996234625) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G037082F00LogValue.hi = N3.frac (2335996234627) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2335996234625 : Int) * (2199023255552 : Int) = (2335996234625 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.lo) = N3.frac (2335996234625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2335996234627 : Int) * (2199023255552 : Int) = (2335996234627 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.hi) = N3.frac (2335996234627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082F00AtanValue.lo = N3.frac (1649030907489) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G037082F00AtanValue.hi = N3.frac (1649030907491) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2335996234625 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (136972979073 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.lo) - (1 : Rat)) = N3.frac (136972979073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14546282406140224346949 : Int) * (136972979073 : Int) * (11084902850794854253994977525760000 : Int) = (1992447635606193036178170468398277 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.lo) - (1 : Rat))) = N3.frac (1992447635606193036178170468398277) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (1649030907489 : Int) * (8660080352183479885933576192 : Int) = (2665999679817837742822734375 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082F00AtanValue.lo) = N3.frac (2665999679817837742822734375) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1992447635606193036178170468398277 : Int) * 8660080352183479885933576192 + (2665999679817837742822734375 : Int) * 11084902850794854253994977525760000) * (11084902850794854253994977525760000 : Int) = (5404927225773025346991270468398277 : Int) * 11084902850794854253994977525760000 * 8660080352183479885933576192 := rfl
  have hBridge57 : ((q11EdgeS002G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F00AtanValue.lo)) = N3.frac (5404927225773025346991270468398277) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2335996234627 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (136972979075 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.hi) - (1 : Rat)) = N3.frac (136972979075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (443396114031794170159799101030400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14546282406140224346949 : Int) * (136972979075 : Int) * (443396114031794170159799101030400 : Int) = (79697905425411424039618036683687 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.hi) - (1 : Rat))) = N3.frac (79697905425411424039618036683687) (443396114031794170159799101030400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (1649030907491 : Int) * (8660080352183479885933576192 : Int) = (2665999679821071156663203125 : Int) * 1008166041246554801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082F00AtanValue.hi) = N3.frac (2665999679821071156663203125) (8660080352183479885933576192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (443396114031794170159799101030400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8660080352183479885933576192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (443396114031794170159799101030400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((79697905425411424039618036683687 : Int) * 8660080352183479885933576192 + (2665999679821071156663203125 : Int) * 443396114031794170159799101030400) * (443396114031794170159799101030400 : Int) = (216197089032250267260774036683687 : Int) * 443396114031794170159799101030400 * 8660080352183479885933576192 := rfl
  have hBridge77 : ((q11EdgeS002G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F00AtanValue.hi)) = N3.frac (216197089032250267260774036683687) (443396114031794170159799101030400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11084902850794854253994977525760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (536114787112 : Int) * 11084902850794854253994977525760000 ≤ (5404927225773025346991270468398277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9433770816894065030820615738621952 rfl
  have hInt80 : (5404927225773025346991270468398277 : Int) * 1099511627776 < ((536114787112 : Int)+1) * 11084902850794854253994977525760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1651132033900789223174361787138047 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F00AtanValue.lo))) = N3.frac (536114787112) 1099511627776 := root129_rdn_cert (536114787112 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (443396114031794170159799101030400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((536114787117 : Int)-1) * 443396114031794170159799101030400 < (216197089032250267260774036683687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65295925354126997557957950963711 rfl
  have hInt84 : (216197089032250267260774036683687 : Int) * 1099511627776 ≤ (536114787117 : Int) * 443396114031794170159799101030400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378100188677667172601841150066688 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F00AtanValue.hi))) = N3.frac (536114787117) 1099511627776 := root129_rup_cert (536114787117 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082F00.g.lo = N3.frac (67014348389) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (536114787112 : Int) * 137438953472 = (67014348389 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F00AtanValue.lo))) = q11EdgeS002G037082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082F00.g.hi = N3.frac (536114787117) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (536114787117 : Int) * 1099511627776 = (536114787117 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F00AtanValue.hi))) = q11EdgeS002G037082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082F00.l.lo = N3.frac (2335996234625) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2335996234625 : Int) * 2199023255552 = (2335996234625 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.lo) = q11EdgeS002G037082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082F00.l.hi = N3.frac (2335996234627) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2335996234627 : Int) * 2199023255552 = (2335996234627 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F00LogValue.hi) = q11EdgeS002G037082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082F00.a.lo = N3.frac (1649030907489) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1649030907489 : Int) * 1099511627776 = (1649030907489 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G037082F00AtanValue.lo = q11EdgeS002G037082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082F00.a.hi = N3.frac (1649030907491) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1649030907491 : Int) * 1099511627776 = (1649030907491 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G037082F00AtanValue.hi = q11EdgeS002G037082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082F00_exact : edge (q11EdgeS002G037082X + frequencyEdge 0) q11EdgeS002G037082Y = q11EdgeS002G037082F00 := by
  rw [q11EdgeS002G037082F00U_exact]
  exact q11EdgeS002G037082F00AtU_exact

end Li2Lean.P0.Q11Data
end
